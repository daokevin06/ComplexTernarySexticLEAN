import TernarySextic.Complex.Intersection

/-! # Quadratic evaluation and products of two linear forms -/

noncomputable section
namespace TernarySextic.Cpx.QuarticBase

def quadValue (p : Directions) : Module.Dual ℂ QuadCoords where
  toFun u := quadEval u (p 0) (p 1) (p 2)
  map_add' := by
    intro u v
    simp [quadEval]
    ring
  map_smul' := by
    intro c u
    simp [quadEval]
    ring

def product₂ (a b : Directions) : QuadCoords :=
  ![a 0*b 0, a 0*b 1+a 1*b 0, a 0*b 2+a 2*b 0,
    a 1*b 1, a 1*b 2+a 2*b 1, a 2*b 2]

theorem quadValue_product (p a b : Directions) :
    quadValue p (product₂ a b) = evDir p a * evDir p b := by
  change a 0*b 0 * p 0^2 + (a 0*b 1+a 1*b 0)*p 0*p 1 + (a 0*b 2+a 2*b 0)*p 0*p 2 +
      a 1*b 1 * p 1^2 + (a 1*b 2+a 2*b 1)*p 1*p 2 + a 2*b 2 * p 2^2 =
    (a 0*p 0 + a 1*p 1 + a 2*p 2) * (b 0*p 0 + b 1*p 1 + b 2*p 2)
  ring

end TernarySextic.Cpx.QuarticBase
