// Run with scala-cli run AffineError.scala
object AffineError extends App {
  // x^3 - x has distinct roots 0, 1, -1 in every odd prime field.
  val d = 3
  for (q <- List(3, 5, 17, 101, 1009)) {
    val e = (q - 1) / 2
    val xs = 0 until q
    def f(x: Int): Int = (x * x * x - x) % q
    val points = xs.map(x => xs.count(y => y * y % q == f(x))).sum
    val plus = xs.count(x => BigInt(f(x)).modPow(e, q) == 1)
    require(points == 2 * plus + xs.count(x => f(x) == 0))
    val t = (1 to e).takeWhile(i => 4 * i * i + d <= e).lastOption.getOrElse(0)
    val r = t.max(1)
    val error = (3 * d + 3) * (33 + 2 * d) * r + 2 * d
    require(r * r <= q && (points - q).abs <= error)
    if (t > 0) {
      val (l, k, m) = (t + 2 * d + 2, 4 * t * t, 2 * t)
      require(m <= e && m * (m * d + k + l) < 2 * l * k && 2 * (k - 1) + d < q)
      require(m * plus <= (l - 1) * q + e * d + k)
    }
    println(s"q=$q  t=$t  points=$points  error=${(points - q).abs}  bound=$error")
  }
}
