import Imscribing.Problems.BirchSwinnertonDyer.RankSupport

namespace MillenniumBirchSwinnertonDyer

/-- The Clay Birch and Swinnerton-Dyer rank conjecture, stated over the
    analytic continuation package: analytic rank equals elliptic rank
    for every elliptic curve `W / ℚ`. -/
def ClayBirchSwinnertonDyer : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (h : W.IsElliptic)
    (bsdData : EllipticCurveBSDData W h),
    analyticRank W h bsdData = ellipticRank W h

end MillenniumBirchSwinnertonDyer
