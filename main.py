import os

# table: '.' 'S' 'E' -> 1, everything else -> 0
_T = bytearray(256)
for _c in b".SE":
    _T[_c] = 1
_T = bytes(_T)
# table for bitset construction: open -> '1', else '0'
_B = bytearray(b"0" * 256)
for _c in b".SE":
    _B[_c] = 49
_B = bytes(_B)
# byte -> 8 bytes of 0/1, LSB first; built lazily in bfs_from (rare path)
# so the common paths do not pay its construction at startup
_EXP = None


def bibfs(m, C, W, s, e, cap=0):
    """Bidirectional BFS. Returns distance, -1, or None if cap exceeded."""
    g = bytearray(W)
    g += m.translate(_T)
    g += bytearray(W + 1)
    s += W
    e += W
    dist = [0] * len(g)
    dist[s] = 1
    dist[e] = -1
    g[s] = 2
    g[e] = 3
    fa = [s]
    fb = [e]
    da = db = 0
    seen = 2
    while fa and fb:
        if len(fa) <= len(fb):
            da += 1
            new = []
            ap = new.append
            nd = da + 1
            for u in fa:
                v = u - 1
                if g[v] == 1:
                    g[v] = 2; dist[v] = nd; ap(v)
                elif g[v] == 3:
                    return da - dist[v] - 1
                v = u + 1
                if g[v] == 1:
                    g[v] = 2; dist[v] = nd; ap(v)
                elif g[v] == 3:
                    return da - dist[v] - 1
                v = u - W
                if g[v] == 1:
                    g[v] = 2; dist[v] = nd; ap(v)
                elif g[v] == 3:
                    return da - dist[v] - 1
                v = u + W
                if g[v] == 1:
                    g[v] = 2; dist[v] = nd; ap(v)
                elif g[v] == 3:
                    return da - dist[v] - 1
            fa = new
        else:
            db += 1
            new = []
            ap = new.append
            nd = -(db + 1)
            for u in fb:
                v = u - 1
                if g[v] == 1:
                    g[v] = 3; dist[v] = nd; ap(v)
                elif g[v] == 2:
                    return db + dist[v] - 1
                v = u + 1
                if g[v] == 1:
                    g[v] = 3; dist[v] = nd; ap(v)
                elif g[v] == 2:
                    return db + dist[v] - 1
                v = u - W
                if g[v] == 1:
                    g[v] = 3; dist[v] = nd; ap(v)
                elif g[v] == 2:
                    return db + dist[v] - 1
                v = u + W
                if g[v] == 1:
                    g[v] = 3; dist[v] = nd; ap(v)
                elif g[v] == 2:
                    return db + dist[v] - 1
            fb = new
        if cap:
            seen += len(fa) + len(fb)
            if seen > cap:
                return None
    return -1


def astar(m, C, W, s, e, sr, sc, er, ec, budget):
    """Bucket A* (Dial), LIFO within a bucket = depth-first tie-break.
    Returns distance, -1, or None if pop budget exceeded."""
    g = bytearray(W)
    g += m.translate(_T)
    g += bytearray(W + 1)
    s += W
    e += W
    er += 1
    dist = [-1] * len(g)
    dist[s] = 0
    h0 = abs(sr - er + 1) + abs(sc - ec)
    buckets = [[] for _ in range(h0 + 1)]
    buckets[h0].append((0, s))
    f = h0
    pops = 0
    while f < len(buckets):
        bucket = buckets[f]
        while bucket:
            d, u = bucket.pop()
            if d != dist[u]:
                continue
            if u == e:
                return d
            pops += 1
            if pops > budget:
                return None
            g[u] = 2
            r, c = divmod(u, W)
            nd = d + 1
            hr = r - er
            if hr < 0:
                hr = -hr
            hc = c - ec
            if hc < 0:
                hc = -hc
            v = u - 1
            if g[v] == 1 and (dist[v] < 0 or nd < dist[v]):
                dist[v] = nd
                nf = nd + hr + (hc - 1 if c > ec else hc + 1)
                if nf >= len(buckets):
                    buckets.extend([] for _ in range(nf - len(buckets) + 1))
                buckets[nf].append((nd, v))
            v = u + 1
            if g[v] == 1 and (dist[v] < 0 or nd < dist[v]):
                dist[v] = nd
                nf = nd + hr + (hc + 1 if c >= ec else hc - 1)
                if nf >= len(buckets):
                    buckets.extend([] for _ in range(nf - len(buckets) + 1))
                buckets[nf].append((nd, v))
            v = u - W
            if g[v] == 1 and (dist[v] < 0 or nd < dist[v]):
                dist[v] = nd
                nf = nd + hc + (hr - 1 if r > er else hr + 1)
                if nf >= len(buckets):
                    buckets.extend([] for _ in range(nf - len(buckets) + 1))
                buckets[nf].append((nd, v))
            v = u + W
            if g[v] == 1 and (dist[v] < 0 or nd < dist[v]):
                dist[v] = nd
                nf = nd + hc + (hr + 1 if r >= er else hr - 1)
                if nf >= len(buckets):
                    buckets.extend([] for _ in range(nf - len(buckets) + 1))
                buckets[nf].append((nd, v))
        f += 1
    return -1


def bitset(m, C, W, R, s, e):
    """Big-int bitset BFS; switches to plain BFS if the frontier stays
    narrow (long corridors), where per-level bigint work is wasted."""
    rows = m.split(b"\n")
    open_mask = 0
    for r, row in enumerate(rows):
        open_mask |= int(row.translate(_B)[::-1], 2) << (r * W)
    sr, sc = divmod(s, W)
    er, ec = divmod(e, W)
    start = 1 << (sr * W + sc)
    target = 1 << (er * W + ec)
    unvisited = open_mask ^ start
    front = start
    d = 0
    while front:
        d += 1
        front = ((front << 1) | (front >> 1) | (front << W) | (front >> W)) & unvisited
        if front & target:
            return d
        unvisited ^= front
        if d & 31 == 0 and front.bit_count() < 24:
            return bfs_from(unvisited, front, d, W, R, er * W + ec)
    return -1


def bfs_from(unvisited, front, d, W, R, target_bit):
    global _EXP
    if _EXP is None:
        _EXP = [bytes((b >> i) & 1 for i in range(8)) for b in range(256)]
    total = R * W
    raw = unvisited.to_bytes((total + 7) // 8, "little")
    g = bytearray(W)
    g += b"".join(_EXP[b] for b in raw)[:total]
    g += bytearray(W + 1)
    e = target_bit + W
    cur = []
    f = front
    while f:
        lsb = f & -f
        idx = lsb.bit_length() - 1 + W
        g[idx] = 2
        cur.append(idx)
        f ^= lsb
    while cur:
        d += 1
        new = []
        ap = new.append
        for u in cur:
            v = u - 1
            if g[v] == 1:
                if v == e:
                    return d
                g[v] = 2; ap(v)
            v = u + 1
            if g[v] == 1:
                if v == e:
                    return d
                g[v] = 2; ap(v)
            v = u - W
            if g[v] == 1:
                if v == e:
                    return d
                g[v] = 2; ap(v)
            v = u + W
            if g[v] == 1:
                if v == e:
                    return d
                g[v] = 2; ap(v)
        cur = new
    return -1


def solve(m):
    C = m.find(b"\n")
    if C < 0:
        C = len(m)
    W = C + 1
    R = (len(m) + 1) // W
    s = m.find(b"S")
    e = m.find(b"E")
    cells = R * C
    walls = m.count(b"#")
    sr, sc = divmod(s, W)
    er, ec = divmod(e, W)
    if walls == 0:
        return abs(sr - er) + abs(sc - ec)
    if cells < 6000:
        return bibfs(m, C, W, s, e)
    density = 1.0 - walls / cells
    if density >= 0.70:
        ans = astar(m, C, W, s, e, sr, sc, er, ec, max(20000, cells // 4))
        if ans is not None:
            return ans
        return bitset(m, C, W, R, s, e)
    if density >= 0.58:
        ans = bibfs(m, C, W, s, e, cap=12000)
        if ans is not None:
            return ans
        return bitset(m, C, W, R, s, e)
    return bibfs(m, C, W, s, e)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = None
    for fn in os.listdir(in_dir):
        if fn.endswith(".in"):
            name = fn
            break
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read()
    mazes = data.rstrip(b"\n").split(b"\n\n")
    out = "\n".join(str(solve(m)) for m in mazes) + "\n"
    with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
        fh.write(out)


main()
