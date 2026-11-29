/* Benchmark charts, drawn in SVG by this script, without library
 * lzbench   : compression ratio vs speed, one curve per compressor across its levels.
 *             measured by bench/bench-lzbench.sh : results/lzbench/<machine>/<date>/lzbench.csv and env.txt.
 * pipelines : effective speeds of command lines through a link of limited speed,
 *             measured by bench/bench-pipeline.sh : results/pipeline/<machine>/<date>/pipeline.csv and env.txt.
 * results/index.csv lists the runs of each benchmark : its first run is shown first, the others in a menu.
 */
(function () {
  "use strict";
  var SVG = "http://www.w3.org/2000/svg";

  /* ===== helpers ===== */

  var el = function (tag, attrs, parent, ns) {
    var e = ns === false ? document.createElement(tag) : document.createElementNS(SVG, tag);
    Object.keys(attrs || {}).forEach(function (k) { e.setAttribute(k, attrs[k]); });
    if (parent) parent.appendChild(e);
    return e;
  };
  var html = function (tag, attrs, parent) { return el(tag, attrs, parent, false); };
  var text = function (parent, x, y, str, attrs) {
    var t = el("text", attrs || {}, parent);
    t.setAttribute("x", x); t.setAttribute("y", y);
    t.textContent = str;
    return t;
  };

  /* speeds : 3 significant digits ; round ones (axis ticks) without trailing zeros */
  var formatSpeed = function (mbps, round) {
    var s = mbps >= 1000 ? (mbps / 1000).toPrecision(3) : mbps.toFixed(mbps >= 10 ? 0 : 1);
    return (round ? String(Number(s)) : s) + (mbps >= 1000 ? " GB/s" : " MB/s");
  };

  /* CSV with a header : rows as objects, by column name */
  var parseCsv = function (str) {
    var lines = str.replace(/\r/g, "").split("\n").filter(function (l) { return l.trim() !== ""; });
    var header = lines.shift().split(",");
    return lines.map(function (l) {
      var f = l.split(","), row = {};
      header.forEach(function (name, i) { row[name] = f[i] === undefined ? "" : f[i]; });
      return row;
    });
  };

  /* env.txt : "key : value" lines */
  var parseEnv = function (str) {
    var env = {};
    str.split("\n").forEach(function (l) {
      var m = /^(\w[\w ]*?)\s*: (.*)$/.exec(l);
      if (m) env[m[1]] = m[2];
    });
    return env;
  };

  var getText = function (url) {
    return fetch(url).then(function (r) { if (!r.ok) throw new Error(url + " : " + r.status); return r.text(); });
  };

  var linScale = function (d0, d1, r0, r1) {
    return function (v) { return r0 + (v - d0) / (d1 - d0) * (r1 - r0); };
  };
  var logScale = function (d0, d1, r0, r1) {
    var l0 = Math.log(d0), l1 = Math.log(d1);
    return function (v) { return r0 + (Math.log(v) - l0) / (l1 - l0) * (r1 - r0); };
  };

  /* ticks from 0 to beyond max, at most n steps of a round size (1, 2, 2.5 or 5 x 10^k) */
  var linearTicks = function (max, n) {
    var base = Math.pow(10, Math.floor(Math.log(max / n) / Math.LN10));
    var multipliers = [ 1, 2, 2.5, 5, 10 ], step = 0, values = [ 0 ];
    for (var i = 0; i < multipliers.length && !step; i++) {
      if (max / (base * multipliers[i]) <= n) step = base * multipliers[i];
    }
    while (values[values.length - 1] < max) values.push(values[values.length - 1] + step);
    return values;
  };

  /* a menu of the runs of a benchmark, when there are several : onSelect(run) is called when one is chosen */
  var machineMenu = function (place, runs, onSelect) {
    if (runs.length < 2) return;
    var select = html("select", { "class": "form-control input-sm", "aria-label": "machine" }, place);
    runs.forEach(function (run, i) {
      html("option", { value: i }, select).textContent = run.machine + " (" + run.date + ")";
    });
    select.addEventListener("change", function () { onSelect(runs[select.value]); });
  };

  /* processor name, from the cpu line of env.txt */
  var cpuName = function (env) {
    return (env.cpu || "").replace(/\((R|TM)\)/g, "").replace(/ CPU @ [\d.]+GHz/, "").replace(/, \d+ threads$/, "");
  };

  /* a group of buttons, one selected : onSelect(i) is called when button i is clicked */
  var buttonGroup = function (labels, selected, onSelect) {
    var group = html("div", { "class": "btn-group btn-group-sm", role: "group" });
    labels.forEach(function (label, i) {
      var button = html("button", { type: "button", "class": "btn " + (i === selected ? "btn-primary" : "btn-default"),
                                    "aria-pressed": i === selected ? "true" : "false" }, group);
      button.innerHTML = label;
      button.addEventListener("click", function () {
        Array.prototype.forEach.call(group.children, function (b) {
          b.className = "btn btn-default";
          b.setAttribute("aria-pressed", "false");
        });
        button.className = "btn btn-primary";
        button.setAttribute("aria-pressed", "true");
        onSelect(i);
      });
    });
    return group;
  };


  /* ===== lzbench : ratio vs speed ===== */

  /* one style per compressor family ; LZ4 is drawn last, on top */
  var families = [
    { name: "LZO",       color: "#898781", width: 1,   marker: "diamond" },
    { name: "Snappy",    color: "#898781", width: 1,   marker: "square" },
    { name: "LZF",       color: "#898781", width: 1,   marker: "triangle" },
    { name: "QuickLZ",   color: "#898781", width: 1,   marker: "triangle-down" },
    { name: "zlib",      color: "#1baf7a", width: 2,   marker: "circle" },
    { name: "zlib-ng",   color: "#1baf7a", width: 2,   marker: "circle-open", dash: "6 3" },
    { name: "Zstandard", color: "#eb6834", width: 2,   marker: "circle" },
    { name: "LZ4",       color: "#2a78d6", width: 2.5, marker: "circle", big: true }
  ];
  var familyOf = function (name) { return families.filter(function (f) { return f.name === name; })[0]; };
  var legendOrder = [ "LZ4", "Zstandard", "zlib", "zlib-ng", "LZO", "Snappy", "LZF", "QuickLZ" ];
  var hidden = {};   /* families hidden from the legend */

  var marker = function (parent, shape, x, y, size, color) {
    var s = size, attrs;
    switch (shape) {
      case "square":        attrs = { d: "M" + (x - s * 0.8) + "," + (y - s * 0.8) + "h" + 1.6 * s + "v" + 1.6 * s + "h" + -1.6 * s + "z" }; break;
      case "diamond":       attrs = { d: "M" + x + "," + (y - s * 1.1) + "l" + s * 1.1 + "," + s * 1.1 + "l" + -s * 1.1 + "," + s * 1.1 + "l" + -s * 1.1 + "," + -s * 1.1 + "z" }; break;
      case "triangle":      attrs = { d: "M" + x + "," + (y - s * 1.1) + "l" + s * 1.1 + "," + s * 1.9 + "h" + -s * 2.2 + "z" }; break;
      case "triangle-down": attrs = { d: "M" + x + "," + (y + s * 1.1) + "l" + s * 1.1 + "," + -s * 1.9 + "h" + -s * 2.2 + "z" }; break;
      default:              return el("circle", { cx: x, cy: y, r: s, fill: shape === "circle-open" ? "var(--surface, #fff)" : color, stroke: shape === "circle-open" ? color : "var(--surface, #fff)",
                                                  "stroke-width": shape === "circle-open" ? 1.5 : 1 }, parent);
    }
    attrs.fill = color; attrs.stroke = "var(--surface, #fff)"; attrs["stroke-width"] = 1;
    return el("path", attrs, parent);
  };

  /* ticks of a log scale : powers of 10, and 2 and 5 times them when there is room */
  var logTicks = function (d0, d1, pxPerDecade) {
    var ticks = [], mults = pxPerDecade > 200 ? [ 1, 2, 5 ] : [ 1 ];
    for (var p = Math.floor(Math.log(d0) / Math.LN10); Math.pow(10, p) <= d1; p++) {
      mults.forEach(function (m) { var v = m * Math.pow(10, p); if (v >= d0 && v <= d1) ticks.push(v); });
    }
    return ticks;
  };

  /* chart of one speed (compression or decompression) vs ratio, for the rows of one run */
  var ScatterChart = function (box, metric, onHover) {
    this.box = box; this.metric = metric; this.onHover = onHover;
  };
  ScatterChart.prototype.draw = function (rows, all, scale) {   /* all : rows of all runs, which set the axes */
    var self = this, key = this.metric === "compression" ? "cSpeed" : "dSpeed", isLog = scale === "log";
    var box = this.box;
    box.innerHTML = "";
    var width = box.clientWidth, height = Math.max(300, Math.min(460, Math.round(width * 0.72)));
    var m = { left: 46, right: isLog ? 14 : 26, top: 12, bottom: 44 };
    var svg = el("svg", { width: width, height: height, viewBox: "0 0 " + width + " " + height, role: "img",
                          "aria-label": "Compression ratio vs " + this.metric + " speed, for each compressor and level" }, box);

    var memcpy = rows.filter(function (r) { return r.family === "memcpy"; })[0];
    var points = rows.filter(function (r) { return r.family !== "memcpy" && familyOf(r.family); });
    var yMax = Math.ceil((Math.max.apply(null, all.map(function (r) { return r.ratio; })) + 0.1) * 2) / 2;
    var y = linScale(1, yMax, height - m.bottom, m.top);
    var x, xTicks;
    if (isLog) {
      var speeds = all.map(function (r) { return r[key]; });
      var xMin = Math.min.apply(null, speeds) / 1.4, xMax = Math.max.apply(null, speeds) * 1.25;
      x = logScale(xMin, xMax, m.left, width - m.right);
      var pxPerDecade = (width - m.left - m.right) / (Math.log(xMax / xMin) / Math.LN10);
      xTicks = logTicks(xMin, xMax, pxPerDecade);
    } else {
      var compSpeeds = all.filter(function (r) { return r.family !== "memcpy" && familyOf(r.family); }).map(function (r) { return r[key]; });
      var maxSpeed = Math.max.apply(null, compSpeeds);
      xTicks = linearTicks(maxSpeed, Math.max(3, Math.floor((width - m.left - m.right) / 75)));
      x = linScale(0, xTicks[xTicks.length - 1], m.left, width - m.right);
    }

    /* grid and axes */
    var grid = el("g", { "class": "chart-grid" }, svg);
    xTicks.forEach(function (v) {
      el("line", { x1: x(v), x2: x(v), y1: m.top, y2: height - m.bottom }, grid);
      text(grid, x(v), height - m.bottom + 16, v === 0 ? "0" : formatSpeed(v, true), { "class": "chart-tick", "text-anchor": "middle" });
    });
    for (var r = 1; r <= yMax + 1e-9; r += 0.5) {
      el("line", { x1: m.left, x2: width - m.right, y1: y(r), y2: y(r) }, grid);
      text(grid, m.left - 6, y(r) + 4, r.toFixed(1), { "class": "chart-tick", "text-anchor": "end" });
    }
    el("line", { "class": "chart-axis", x1: m.left, x2: width - m.right, y1: height - m.bottom, y2: height - m.bottom }, svg);
    text(svg, (m.left + width - m.right) / 2, height - 8,
         (this.metric === "compression" ? "Compression" : "Decompression") + " speed" + (isLog ? " (log scale)" : ""),
         { "class": "chart-axis-title", "text-anchor": "middle" });
    text(svg, 0, 0, "Compression ratio", { "class": "chart-axis-title", "text-anchor": "middle",
                                           transform: "translate(12," + (m.top + height - m.bottom) / 2 + ") rotate(-90)" });

    /* memcpy : the speed of a plain memory copy (shown on the log scale ; off-scale on linear) */
    if (isLog && memcpy) {
      el("line", { "class": "chart-ref", x1: x(memcpy[key]), x2: x(memcpy[key]), y1: m.top, y2: height - m.bottom }, svg);
      text(svg, x(memcpy[key]) - 4, m.top + 10, "memcpy", { "class": "chart-ref-label", "text-anchor": "end" });
    }

    /* one curve per family, through its levels */
    this.marks = [];
    families.forEach(function (f) {
      if (hidden[f.name]) return;
      var pts = points.filter(function (p) { return p.family === f.name; }).sort(function (a, b) { return a.level - b.level; });
      if (!pts.length) return;
      var g = el("g", {}, svg);
      if (pts.length > 1) {
        el("polyline", { points: pts.map(function (p) { return x(p[key]).toFixed(1) + "," + y(p.ratio).toFixed(1); }).join(" "),
                         fill: "none", stroke: f.color, "stroke-width": f.width, "stroke-dasharray": f.dash || "none",
                         "stroke-linejoin": "round" }, g);
      }
      pts.forEach(function (p) {
        marker(g, f.marker, x(p[key]), y(p.ratio), f.big ? 4.5 : 3.5, f.color);
        self.marks.push({ row: p, x: x(p[key]), y: y(p.ratio) });
      });
    });

    /* hover : the nearest point within reach, highlighted in all charts */
    this.ring = el("circle", { "class": "chart-ring", r: 8, cx: -99, cy: -99 }, svg);
    this.tip = html("div", { "class": "chart-tip" }, box);
    var overlay = el("rect", { x: 0, y: 0, width: width, height: height, fill: "transparent" }, svg);
    var nearest = function (evt) {
      var rect = svg.getBoundingClientRect(), px = evt.clientX - rect.left, py = evt.clientY - rect.top, best = null, bestD = 24 * 24;
      self.marks.forEach(function (mk) {
        var d = (mk.x - px) * (mk.x - px) + (mk.y - py) * (mk.y - py);
        if (d < bestD) { bestD = d; best = mk; }
      });
      return best;
    };
    var move = function (evt) { var mk = nearest(evt); self.onHover(mk ? mk.row : null, self); };
    overlay.addEventListener("pointermove", move);
    overlay.addEventListener("pointerdown", move);
    overlay.addEventListener("pointerleave", function () { self.onHover(null, self); });
  };
  ScatterChart.prototype.highlight = function (row, withTip) {
    var mk = row && this.marks.filter(function (k) { return k.row === row; })[0];
    this.ring.setAttribute("cx", mk ? mk.x : -99);
    this.ring.setAttribute("cy", mk ? mk.y : -99);
    if (!mk || !withTip) { this.tip.style.display = "none"; return; }
    this.tip.innerHTML = "<strong>" + row.name + "</strong> <span class=\"chart-tip-version\">" + row.family + " " + row.version + "</span><br/>" +
                         "ratio " + row.ratio.toFixed(3) + "<br/>compression " + formatSpeed(row.cSpeed) + "<br/>decompression " + formatSpeed(row.dSpeed);
    this.tip.style.display = "block";
    var left = mk.x + 12, top = mk.y - 12;
    if (left + this.tip.offsetWidth > this.box.clientWidth) left = mk.x - 12 - this.tip.offsetWidth;
    if (top + this.tip.offsetHeight > this.box.clientHeight) top = this.box.clientHeight - this.tip.offsetHeight;
    this.tip.style.left = Math.max(0, left) + "px";
    this.tip.style.top = Math.max(0, top) + "px";
  };

  var lzbench = { runs: [], rows: [], charts: [], scale: "linear" };   /* runs : { machine, date, dir, rows, env } */

  var drawLegend = function (place) {
    place.innerHTML = "";
    legendOrder.forEach(function (name) {
      var f = familyOf(name);
      if (!lzbench.rows.some(function (r) { return r.family === name; })) return;
      var b = html("button", { type: "button", "class": "chart-legend-item" + (hidden[name] ? " off" : ""), "aria-pressed": hidden[name] ? "false" : "true",
                               title: "show or hide " + name }, place);
      var sw = el("svg", { width: 26, height: 12, "aria-hidden": "true" }, b);
      el("line", { x1: 1, x2: 25, y1: 6, y2: 6, stroke: f.color, "stroke-width": f.width, "stroke-dasharray": f.dash || "none" }, sw);
      marker(sw, f.marker, 13, 6, 3.5, f.color);
      b.appendChild(document.createTextNode(name));
      b.addEventListener("click", function () {
        hidden[name] = !hidden[name];
        drawLegend(place);
        drawLzbench();
      });
    });
  };

  /* the run's environment, from env.txt */
  var describeRun = function (run) {
    var env = run.env;
    var files = "All measurements: <a href=\"" + run.dir + "/lzbench.csv\">lzbench.csv</a>, system: <a href=\"" + run.dir + "/env.txt\">env.txt</a>.";
    if (!env) return files;
    var compiler = (env.compilers || "").split(" ; ")[0];
    compiler = /clang/.test(compiler) ? "clang " + (/clang version ([\d.]+)/.exec(compiler) || [ "", "" ])[1]
                                      : "gcc " + (/\) (\d+(\.\d+)*)/.exec(compiler) || [ "", "" ])[1];
    var cpu = cpuName(env);
    var system = (env.system || "").split(", kernel")[0];
    var lzb = (env.lzbench || "").split(",")[0];
    var ownBuild = /^lz4 only : \S/.test(env.jcc || "");   /* lz4 with the options of its own build */
    return "Measured on " + env.date + ", on " + cpu + ", " + system + ", with " + lzb + " compiled by " + compiler +
           (ownBuild ? " (lz4 with the options of its own build)" : "") +
           ". Single thread, Silesia corpus as a tar, fastest of iterations lasting at least 1 s (compression) and 2 s (decompression). " +
           files + " Script: <a href=\"https://github.com/lz4/lz4/blob/gh-pages/bench/bench-lzbench.sh\">bench-lzbench.sh</a>.";
  };

  /* a selection, the rows of lz4's README table (see readme-table.md in bench-lzbench.sh), by compression speed */
  var selection = [ "lz4 -1", "lzo1x -1", "quicklz -1", "snappy", "zstd -1", "lzf -1", "zlib-ng -1", "zlib -1", "lz4 -9", "zlib -6" ];
  var speedBarCell = function (speed, maxSpeed) {
    var pct = Math.max(2, Math.round(speed / maxSpeed * 100));
    return "<td class=\"chart-bar-cell\">" + formatSpeed(speed) +
           "<span class=\"chart-bar-track\" aria-hidden=\"true\"><span class=\"chart-bar\" style=\"width:" + pct + "%\"></span></span></td>";
  };
  var drawTable = function (place) {
    var comps = lzbench.rows.filter(function (r) { return selection.indexOf(r.name) >= 0; })
                            .sort(function (a, b) { return b.cSpeed - a.cSpeed; });
    var maxC = Math.max.apply(null, comps.map(function (r) { return r.cSpeed; }));
    var maxD = Math.max.apply(null, comps.map(function (r) { return r.dSpeed; }));
    var rows = lzbench.rows.filter(function (r) { return r.family === "memcpy"; }).concat(comps);
    var t = "<table class=\"table table-condensed chart-table\"><thead><tr><th>Compressor</th><th></th><th>Ratio</th>" +
            "<th>Compression</th><th>Decompression</th></tr></thead><tbody>";
    rows.forEach(function (r) {
      var isRef = r.family === "memcpy";
      var cls = r.family === "LZ4" ? " class=\"chart-table-lz4\"" : isRef ? " class=\"chart-table-ref\"" : "";
      t += "<tr" + cls + "><td>" + r.name + "</td><td>" +
           (r.version ? r.family + " " + r.version : "") + "</td><td>" + r.ratio.toFixed(3) + "</td>" +
           (isRef ? "<td class=\"chart-bar-cell\">" + formatSpeed(r.cSpeed) + "</td><td class=\"chart-bar-cell\">" + formatSpeed(r.dSpeed) + "</td>"
                  : speedBarCell(r.cSpeed, maxC) + speedBarCell(r.dSpeed, maxD)) +
           "</tr>";
    });
    place.innerHTML = t + "</tbody></table>";
  };

  var drawLzbench = function () {
    var all = [];
    lzbench.runs.forEach(function (run) { all = all.concat(run.rows); });
    lzbench.charts.forEach(function (c) { c.draw(lzbench.rows, all, lzbench.scale); });
  };

  var loadRun = function (run) {
    return Promise.all([ getText(run.dir + "/lzbench.csv"), getText(run.dir + "/env.txt").catch(function () { return ""; }) ])
      .then(function (replies) {
        run.rows = parseCsv(replies[0]).map(function (r) {
          return { family: r.family, name: r.name, level: Number(r.level), version: r.version, ratio: Number(r.ratio),
                   cSpeed: Number(r.compression_MBps), dSpeed: Number(r.decompression_MBps) };
        });
        run.env = replies[1] ? parseEnv(replies[1]) : null;
      });
  };

  var showRun = function (run, root) {
    lzbench.rows = run.rows;
    drawTable(root.querySelector(".chart-table-place"));
    drawLegend(root.querySelector(".chart-legend"));
    drawLzbench();
    root.querySelector(".chart-env").innerHTML = describeRun(run);
  };

  var setupLzbench = function (root, runs) {
    root.innerHTML =
      "<div class=\"chart-machine\"></div>" +
      "<div class=\"chart-table-place\"></div>" +
      "<div class=\"chart-controls\"><div class=\"chart-scale\"></div><div class=\"chart-legend\"></div></div>" +
      "<div class=\"row\">" +
      "<div class=\"col-md-6\"><h4 class=\"chart-title\">Ratio vs decompression speed <small>farther up and right is better</small></h4>" +
      "<div class=\"chart-box\" data-metric=\"decompression\"></div></div>" +
      "<div class=\"col-md-6\"><h4 class=\"chart-title\">Ratio vs compression speed <small>farther up and right is better</small></h4>" +
      "<div class=\"chart-box\" data-metric=\"compression\"></div></div>" +
      "</div>" +
      "<p class=\"chart-env\"></p>";
    var onHover = function (row, from) {
      lzbench.charts.forEach(function (c) { c.highlight(row, c === from); });
    };
    Array.prototype.forEach.call(root.querySelectorAll(".chart-box"), function (box) {
      lzbench.charts.push(new ScatterChart(box, box.getAttribute("data-metric"), onHover));
    });
    root.querySelector(".chart-scale").appendChild(buttonGroup([ "Linear", "Log" ], 0, function (i) {
      lzbench.scale = i === 0 ? "linear" : "log";
      drawLzbench();
    }));
    lzbench.runs = runs;
    machineMenu(root.querySelector(".chart-machine"), runs, function (run) { showRun(run, root); });
    return Promise.all(runs.map(loadRun)).then(function () { showRun(runs[0], root); });
  };


  /* ===== pipelines : measured effective speeds, for a selected link =====
   * Transfers : default settings, or a single compression thread, whose command lines end with -T1 or -p 1 */

  var pipeline = [];   /* rows of the run shown : { scenario, link, linkSpeed, compressor, speed, version } */
  var scenarios = { read: { defaultLink: "SATA SSD" }, transfer: { defaultLink: "5 GbE", singleThread: false } };

  var isSingleThreadVariant = function (command) { return / (-T1|-p 1)$/.test(command); };
  var hasSingleThreadVariant = function (command) {
    return pipeline.some(function (p) { return isSingleThreadVariant(p.compressor) && p.compressor.replace(/ (-T1|-p 1)$/, "") === command; });
  };

  /* crossover view : effective speed across all measured link speeds (log X, linear Y) */
  var crossoverStyles = [
    { match: /^no compression$/, color: "#898781", width: 1.5, dash: "5 4" },
    { match: /^lzop -1/,         color: "#898781", width: 1.2 },
    { match: /^gzip -1/,         color: "#1baf7a", width: 1.5 },
    { match: /^pigz -1/,         color: "#1baf7a", width: 1.5, dash: "5 3" },
    { match: /^zstd -1/,         color: "#eb6834", width: 2 },
    { match: /^lz4 -9/,          color: "#2a78d6", width: 2,   dash: "6 3" },
    { match: /^lz4 -1/,          color: "#2a78d6", width: 2.5 }
  ];
  var styleForPipeline = function (cmd) {
    for (var i = 0; i < crossoverStyles.length; i++) {
      if (crossoverStyles[i].match.test(cmd)) return crossoverStyles[i];
    }
    return null;
  };

  var drawPipelineCrossover = function (scenarioName, box, title) {
    var scenario = scenarios[scenarioName];
    var rows = pipeline.filter(function (p) {
      if (p.scenario !== scenarioName) return false;
      return scenario.singleThread ? (isSingleThreadVariant(p.compressor) || !hasSingleThreadVariant(p.compressor))
                                   : !isSingleThreadVariant(p.compressor);
    });
    var links = rows.filter(function (p) { return p.compressor === "no compression"; })
                    .sort(function (a, b) { return a.linkSpeed - b.linkSpeed; });
    if (links.length < 2) return;
    title.innerHTML = "Across link speeds <small>measured effective speed (MB/s of original data) vs link bandwidth: higher is better</small>";
    box.innerHTML = "";
    var width = box.clientWidth, height = Math.max(280, Math.min(360, Math.round(width * 0.5)));
    var m = { top: 14, right: 98, bottom: 44, left: 66 };
    var svg = el("svg", { width: width, height: height, viewBox: "0 0 " + width + " " + height, role: "img",
                          "aria-label": "effective speed across link speeds" }, box);
    var tip = html("div", { "class": "chart-tip" }, box);

    var x = logScale(links[0].linkSpeed, links[links.length - 1].linkSpeed, m.left, width - m.right);
    var series = [];
    crossoverStyles.forEach(function (st) {
      var pts = rows.filter(function (p) { return st.match.test(p.compressor); })
                    .sort(function (a, b) { return a.linkSpeed - b.linkSpeed; });
      if (pts.length) series.push({ name: pts[0].compressor, style: st, pts: pts });
    });
    var maxY = Math.max.apply(null, series.reduce(function (a, s) {
      return a.concat(s.pts.map(function (p) { return p.speed; }));
    }, [ 1 ]));
    var yTicks = linearTicks(maxY, 5);
    var y = linScale(0, yTicks[yTicks.length - 1], height - m.bottom, m.top);

    /* grid and axes */
    var grid = el("g", { "class": "chart-grid" }, svg);
    yTicks.forEach(function (v) {
      el("line", { x1: m.left, x2: width - m.right, y1: y(v), y2: y(v) }, grid);
      text(grid, m.left - 8, y(v) + 4, v === 0 ? "0" : formatSpeed(v, true), { "class": "chart-tick", "text-anchor": "end" });
    });
    links.forEach(function (lk) {
      var lx = x(lk.linkSpeed);
      el("line", { x1: lx, x2: lx, y1: m.top, y2: height - m.bottom }, grid);
      text(grid, lx, height - m.bottom + 15, lk.link.replace("Internet ", "").replace(" PCIe 3.0 x4", ""),
           { "class": "chart-tick", "text-anchor": "middle" });
      text(grid, lx, height - m.bottom + 29, formatSpeed(lk.linkSpeed, true),
           { "class": "chart-tick", "text-anchor": "middle", "font-size": "11" });
    });
    el("line", { "class": "chart-axis", x1: m.left, x2: width - m.right, y1: height - m.bottom, y2: height - m.bottom }, svg);
    el("line", { "class": "chart-axis", x1: m.left, x2: m.left, y1: m.top, y2: height - m.bottom }, svg);

    /* curves and right-hand labels (nudged apart vertically if too close) */
    var endLabels = [];
    series.forEach(function (s) {
      var d = s.pts.map(function (p, i) { return (i ? "L" : "M") + x(p.linkSpeed).toFixed(1) + "," + y(p.speed).toFixed(1); }).join("");
      var pa = { d: d, fill: "none", stroke: s.style.color, "stroke-width": s.style.width };
      if (s.style.dash) pa["stroke-dasharray"] = s.style.dash;
      el("path", pa, svg);
      s.pts.forEach(function (p) {
        marker(svg, "circle", x(p.linkSpeed), y(p.speed), s.style.width >= 2 ? 3.5 : 2.8, s.style.color);
      });
      var last = s.pts[s.pts.length - 1];
      endLabels.push({ name: s.name, color: s.style.color, y: y(last.speed), bold: /^lz4/.test(s.name) });
    });
    endLabels.sort(function (a, b) { return a.y - b.y; });
    for (var i = 1; i < endLabels.length; i++) {
      if (endLabels[i].y - endLabels[i - 1].y < 13) endLabels[i].y = endLabels[i - 1].y + 13;
    }
    endLabels.forEach(function (lb) {
      var attrs = { fill: lb.color, "font-size": "11.5" };
      if (lb.bold) attrs["font-weight"] = "700";
      text(svg, width - m.right + 7, lb.y + 4, lb.name, attrs);
    });

    /* interactive hover guide snapped to nearest measured link */
    var guide = el("line", { "class": "chart-ref", y1: m.top, y2: height - m.bottom, style: "display:none" }, svg);
    var showLink = function (lk) {
      if (!lk) { guide.style.display = "none"; tip.style.display = "none"; return; }
      var lx = x(lk.linkSpeed);
      guide.setAttribute("x1", lx); guide.setAttribute("x2", lx); guide.style.display = "";
      var atLink = series.map(function (s) {
        var pt = s.pts.filter(function (p) { return p.link === lk.link; })[0];
        return pt ? { name: s.name, speed: pt.speed, color: s.style.color } : null;
      }).filter(Boolean).sort(function (a, b) { return b.speed - a.speed; });
      tip.innerHTML = "<strong>" + lk.link + "</strong> <span class=\"chart-tip-version\">(" + formatSpeed(lk.linkSpeed, true) + ")</span><br/>" +
        atLink.map(function (r) {
          return "<span style=\"color:" + r.color + "\">&#9632;</span> " + r.name + ": <strong>" + formatSpeed(r.speed) + "</strong>";
        }).join("<br/>");
      tip.style.display = "block";
      var left = lx + 12;
      if (left + tip.offsetWidth > box.clientWidth) left = lx - 12 - tip.offsetWidth;
      tip.style.left = Math.max(4, left) + "px";
      tip.style.top = (m.top + 4) + "px";
    };
    var nearestLink = function (evt) {
      var rect = svg.getBoundingClientRect(), mx = evt.clientX - rect.left, best = null, bestD = Infinity;
      links.forEach(function (lk) {
        var d = Math.abs(x(lk.linkSpeed) - mx);
        if (d < bestD) { bestD = d; best = lk; }
      });
      return bestD < 80 ? best : null;
    };
    var ov = el("rect", { x: m.left, y: m.top, width: width - m.left - m.right, height: height - m.top - m.bottom, fill: "transparent" }, svg);
    ov.addEventListener("mousemove", function (evt) { showLink(nearestLink(evt)); });
    ov.addEventListener("mouseleave", function () { showLink(null); });
    ov.addEventListener("touchstart", function (evt) { if (evt.touches.length === 1) showLink(nearestLink(evt.touches[0])); }, { passive: true });
  };

  var drawPipeline = function (scenarioName) {
    var scenario = scenarios[scenarioName];
    var box = document.querySelector(".benchmark-chart[data-scenario=" + scenarioName + "]");
    var title = document.querySelector(".benchmark-title[data-scenario=" + scenarioName + "]");
    if (scenario.selected === "__all__") { drawPipelineCrossover(scenarioName, box, title); return; }
    var rows = pipeline.filter(function (p) {
      if (p.scenario !== scenarioName || p.link !== scenario.selected) return false;
      return scenario.singleThread ? (isSingleThreadVariant(p.compressor) || !hasSingleThreadVariant(p.compressor))
                                   : !isSingleThreadVariant(p.compressor);
    }).sort(function (a, b) { return b.speed - a.speed; });
    if (!rows.length) return;
    title.innerHTML = scenario.selected + " (" + formatSpeed(rows[0].linkSpeed, true) + ") <small>measured speed, MB/s of original data: higher is better</small>";
    box.innerHTML = "";
    var barH = 22, gap = 7, m = { top: 4, bottom: 26, right: 70 };
    var width = box.clientWidth, height = m.top + rows.length * (barH + gap) + m.bottom;
    var svg = el("svg", { width: width, height: height, viewBox: "0 0 " + width + " " + height, role: "img",
                          "aria-label": "measured speed of each command line" }, box);
    /* labels first : the longest one sets the left margin */
    var labels = rows.map(function (p) { return text(svg, 0, 0, p.compressor, { "class": "chart-label", "text-anchor": "end" }); });
    var left = 8 + Math.max.apply(null, labels.map(function (t) { return t.getComputedTextLength(); }));
    var max = Math.max.apply(null, rows.map(function (p) { return p.speed; }));
    var ticks = linearTicks(max, Math.max(2, Math.floor((width - left - m.right) / 80)));
    var x = linScale(0, ticks[ticks.length - 1], left, width - m.right);
    var grid = el("g", { "class": "chart-grid" }, svg);
    ticks.forEach(function (v) {
      el("line", { x1: x(v), x2: x(v), y1: m.top, y2: height - m.bottom }, grid);
      text(grid, x(v), height - m.bottom + 16, v === 0 ? "0" : formatSpeed(v, true), { "class": "chart-tick", "text-anchor": "middle" });
    });
    rows.forEach(function (p, i) {
      var top = m.top + i * (barH + gap), color = p.compressor === "no compression" ? "var(--bar-ref, #c3c2b7)" : /^lz4/.test(p.compressor) ? "var(--bar-lz4, #2a78d6)" : "var(--bar-other, #a9bfe6)";
      labels[i].setAttribute("x", left - 8); labels[i].setAttribute("y", top + barH / 2 + 4);
      var bar = el("rect", { x: left, y: top, width: Math.max(1, x(p.speed) - left), height: barH, rx: 3, fill: color }, svg);
      el("title", {}, bar).textContent = p.compressor + ": " + formatSpeed(p.speed);
      text(svg, x(p.speed) + 5, top + barH / 2 + 4, formatSpeed(p.speed), { "class": "chart-value" });
    });
    el("line", { "class": "chart-axis", x1: left, x2: left, y1: m.top, y2: height - m.bottom }, svg);
  };

  /* the run : date, system, versions of the programs as measured ("lz4 1.11.1, zstd 1.5.7, ..."), files */
  var describePipelineRun = function (run, scenarioName) {
    var env = run.env || {}, versions = {}, list = [];
    run.rows.forEach(function (p) {
      if (p.scenario === scenarioName && p.version) versions[p.compressor.split(" ")[0]] = p.version.replace(/^v/, "");
    });
    Object.keys(versions).forEach(function (prog) { list.push(prog + " " + versions[prog]); });
    var where = [ cpuName(env), (env.system || "").split(", kernel")[0] ].filter(Boolean).join(", ");
    return (env.date ? "Measured on " + env.date + (where ? ", on " + where : "") + ". " : "") +
           (list.length ? "Versions: " + list.join(", ") + ". " : "") +
           "All measurements: <a href=\"" + run.dir + "/pipeline.csv\">pipeline.csv</a>, system: <a href=\"" + run.dir + "/env.txt\">env.txt</a>.";
  };

  /* default compression threads of the run, from env.txt ("threads : lz4 6, zstd 2, pigz 8 ...") */
  var describeThreads = function (env) {
    var parts = [];
    [ "lz4", "pigz", "zstd" ].forEach(function (prog) {
      var m = new RegExp("\\b" + prog + " (\\d+)").exec((env && env.threads) || "");
      if (!m) return;
      parts.push("<code>" + prog + "</code> " + (parts.length ? "with " + m[1] : "compresses with " + m[1] + (m[1] === "1" ? " thread" : " threads")));
    });
    return parts.length ? "By default, on this system, " + parts.join(", ") + ", <code>gzip</code> and <code>lzop</code> with 1." : "";
  };

  var loadPipelineRun = function (run) {
    return Promise.all([ getText(run.dir + "/pipeline.csv"), getText(run.dir + "/env.txt").catch(function () { return ""; }) ])
      .then(function (replies) {
        run.rows = parseCsv(replies[0]).map(function (r) {
          return { scenario: r.scenario, link: r.link, linkSpeed: Number(r.link_MBps), compressor: r.compressor,
                   speed: Number(r.effective_MBps), version: r.version || "" };
        });
        run.env = replies[1] ? parseEnv(replies[1]) : null;
      });
  };

  /* the link selected stays selected when the run changes, if the run has it */
  var showPipelineRun = function (run) {
    pipeline = run.rows;
    Array.prototype.forEach.call(document.querySelectorAll(".pipeline-threads"), function (e) { e.innerHTML = describeThreads(run.env); });
    Object.keys(scenarios).forEach(function (scenarioName) {
      var scenario = scenarios[scenarioName];
      document.querySelector(".benchmark-versions[data-scenario=" + scenarioName + "]").innerHTML = describePipelineRun(run, scenarioName);
      var place = document.querySelector(".benchmark-links[data-scenario=" + scenarioName + "]");
      place.innerHTML = "";
      var links = pipeline.filter(function (p) { return p.scenario === scenarioName && p.compressor === "no compression"; });
      var names = links.map(function (link) { return link.link; }).concat([ "__all__" ]);
      var labels = links.map(function (link) { return link.link + "<br/><small>" + formatSpeed(link.linkSpeed, true) + "</small>"; })
                        .concat([ "All links<br/><small>crossover</small>" ]);
      if (names.indexOf(scenario.selected) < 0) scenario.selected = names.indexOf(scenario.defaultLink) >= 0 ? scenario.defaultLink : names[0];
      place.appendChild(buttonGroup(
        labels,
        names.indexOf(scenario.selected),
        function (i) { scenario.selected = names[i]; drawPipeline(scenarioName); }));
      if (scenario.singleThread !== undefined) {
        var modes = buttonGroup([ "Default settings<br/><small>compression</small>", "Single thread<br/><small>compression</small>" ],
                                scenario.singleThread ? 1 : 0,
                                function (i) { scenario.singleThread = i === 1; drawPipeline(scenarioName); });
        place.appendChild(modes);
      }
      drawPipeline(scenarioName);
    });
  };

  var setupPipeline = function (runs) {
    machineMenu(document.querySelector(".pipeline-machine"), runs, showPipelineRun);
    return Promise.all(runs.map(loadPipelineRun)).then(function () { if (runs.length) showPipelineRun(runs[0]); });
  };


  /* ===== setup ===== */

  /* charts are drawn at the width of their container : redraw them when the width changes.
   * Not the height : mobile browsers change it when the address bar hides, while scrolling.
   * Redraw on tab switch too, in case the window width changed while a tab was hidden. */
  var drawAll = function () {
    drawLzbench();
    Object.keys(scenarios).forEach(function (s) { if (scenarios[s].selected) drawPipeline(s); });
  };
  var redrawOnResize = function () {
    var width = document.documentElement.clientWidth, timer;
    window.addEventListener("resize", function () {
      if (document.documentElement.clientWidth === width) return;
      width = document.documentElement.clientWidth;
      clearTimeout(timer);
      timer = setTimeout(drawAll, 200);
    });
    document.addEventListener("click", function (evt) {
      if (evt.target.closest && evt.target.closest("[data-toggle=tab]")) setTimeout(drawAll, 0);
    });
  };

  var showLoadError = function () {
    var msg = "<p class=\"chart-fallback\">Could not load benchmark data. Raw results are available in <a href=\"../results/index.csv\">results/index.csv</a>.</p>";
    var root = document.getElementById("lzbench-charts");
    if (root && !root.querySelector("svg")) root.innerHTML = msg;
    Array.prototype.forEach.call(document.querySelectorAll(".benchmark-chart"), function (box) {
      if (!box.querySelector("svg")) box.innerHTML = msg;
    });
  };

  getText("../results/index.csv").then(function (str) {
    var runs = parseCsv(str).map(function (r) { return { benchmark: r.benchmark, machine: r.machine, date: r.date, dir: "../results/" + r.dir }; });
    var runsOf = function (benchmark) { return runs.filter(function (r) { return r.benchmark === benchmark; }); };
    var root = document.getElementById("lzbench-charts");
    return Promise.all([ root ? setupLzbench(root, runsOf("lzbench")) : null, setupPipeline(runsOf("pipeline")) ]);
  }).then(redrawOnResize).catch(showLoadError);
})();
