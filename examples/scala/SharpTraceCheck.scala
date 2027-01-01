// Run with scala-cli run SharpTraceCheck.scala
// Regression for Curves.SharpTraceFromPointCounts: y^2 = x^3 - x over F_5 (g = 1, one point at infinity).
// N_r = number of points over F_{5^r} including infinity. With L = 1 + c1 T + c2 T^2 = prod (1 - a T),
// power sums satisfy p_r = (q^r + 1) - N_r. Checks N_1 = 8, c1 = 2, the identity for r = 1..4,
// and z^2 <= (2g)^2 q.
object SharpTraceCheck extends App {
  val p = 5
  val g = 1
  // F_{p^r} = F_p[t]/(m), elements as coefficient vectors (little endian), m monic irreducible of degree r.
  def polyMulMod(a: Vector[Int], b: Vector[Int], m: Vector[Int]): Vector[Int] = {
    val r = m.length - 1
    val prod = Array.fill(2 * r)(0)
    for (i <- 0 until r; j <- 0 until r) prod(i + j) = (prod(i + j) + a(i) * b(j)) % p
    for (k <- 2 * r - 1 to r by -1) {
      val c = prod(k)
      if (c != 0) for (i <- 0 to r) prod(k - r + i) = (((prod(k - r + i) - c * m(i)) % p) + p) % p
    }
    prod.take(r).toVector
  }
  def elements(r: Int): Seq[Vector[Int]] =
    (0 until math.pow(p, r).toInt).map(n => Vector.tabulate(r)(i => (n / math.pow(p, i).toInt) % p))
  // Irreducible: the monic degree-r polynomial with no root-free factor; test by x^(p^r) = x and x^(p^d) != x for d | r, d < r.
  def irreducible(r: Int): Vector[Int] = {
    val cands = elements(r).map(_ :+ 1)
    cands.find { m =>
      if (r == 1) true else {
        val x = Vector.tabulate(r)(i => if (i == 1) 1 else 0)
        // x^(p^k) by repeated p-th powering
        def powP(a: Vector[Int]): Vector[Int] = (1 until p).foldLeft(a)((acc, _) => polyMulMod(acc, a, m))
        val xs = Iterator.iterate(x)(powP).take(r + 1).toVector
        xs(r) == x && (1 until r).filter(r % _ == 0).forall(d => xs(d) != x)
      }
    }.get
  }
  def points(r: Int): Int = {
    val m = irreducible(r)
    val els = elements(r)
    def mul(a: Vector[Int], b: Vector[Int]) = polyMulMod(a, b, m)
    def sub(a: Vector[Int], b: Vector[Int]) = a.zip(b).map { case (u, v) => ((u - v) % p + p) % p }
    val sq = els.groupBy(y => mul(y, y)).view.mapValues(_.size).toMap
    val affine = els.map { x => sq.getOrElse(sub(mul(mul(x, x), x), x), 0) }.sum
    affine + 1
  }
  val N = (1 to 4).map(r => r -> points(r)).toMap
  val q = p
  val qr = (1 to 4).map(r => r -> BigInt(q).pow(r).toInt).toMap
  val pow = (1 to 4).map(r => r -> (qr(r) + 1 - N(r))).toMap // power sums of L
  require(N(1) == 8, s"N1 = ${N(1)}")
  // Newton: c1 = -p1, c2 = (c1 p1 ... ) : e1 = p1, e2 = (e1 p1 - p2)/2, L = 1 - e1 T + e2 T^2.
  val c1 = -pow(1)
  val e2 = (pow(1) * pow(1) - pow(2)) / 2
  val c2 = e2
  require(c1 == 2, s"c1 = $c1")
  require(c2 == 5, s"c2 = $c2") // functional equation: c2 = q
  // p3 = e1 p2 - e2 p1, p4 = e1 p3 - e2 p2
  val e1 = pow(1)
  require(pow(3) == e1 * pow(2) - e2 * pow(1))
  require(pow(4) == e1 * pow(3) - e2 * pow(2))
  // coarse windows and sharp bound
  for (j <- 1 to 2) require(math.abs(pow(2 * j)) <= 5 * math.pow(q, j)) // C = 5 is ample here
  require(c1 * c1 <= (2 * g) * (2 * g) * q)
  println(s"N = ${N.toSeq.sortBy(_._1).map(_._2)}, p_r = ${pow.toSeq.sortBy(_._1).map(_._2)}, c1 = $c1, c2 = $c2, c1^2 = ${c1 * c1} <= ${4 * g * g * q}")
}
