module
public import Resonant.CylinderOp.Curved

@[expose] public noncomputable section
namespace Corner.CylinderOp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {D₀ : Cylinder} {ρ σ : ℝ} {V : Matrix} {u₀ w₀ : Triple}
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {u₀' w₀' y₀' : Packet r₀}
  {i₀ : Fin r₀} {m₀ : ℤ}
variable {F₀ G₀ : JetPull.Slot → ℂ} {φ : ℝ} {q₀ : JetPull.Slot}


def factor (M : Cylinder) (h : ℝ) := asWave (valU M h)

lemma val_diff (hd : Valid M h) (hp : InBand h p) (q : Plane) :
    fderiv ℝ (valU M h) p q = valU M h p * fderiv ℝ (logVal M h) p q := by
  have hh := ((hd.valU_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have he := hh.log (hd.valU_pos hp).ne'
  unfold logVal
  rw [he.fderiv]
  simp only [smul_apply,smul_eq_mul]
  have hu := hd.valU_pos hp
  field_simp

lemma factor_z (hd : Valid M h) (hp : InBand h p) :
    HasDerivAt (fun t => factor M h t p.2)
      (factor M h p.1 p.2 * (rateZ M h p:ℂ)) p.1 := by
  have ht := ((hd.valU_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have he := (ht.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).ofReal_comp
  rw [val_diff hd hp,Complex.ofReal_mul] at he
  exact he

lemma factor_x (hd : Valid M h) (hp : InBand h p) :
    HasDerivAt (factor M h p.1)
      (factor M h p.1 p.2 * (fderiv ℝ (logVal M h) p (0,1):ℂ)) p.2 := by
  have ht := ((hd.valU_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have he := (ht.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).ofReal_comp
  rw [val_diff hd hp,Complex.ofReal_mul] at he
  exact he

lemma weighted (hm : ModelSmooth M) (hd : Valid M h) (S : Scale) (hp : central h p)
    (hf : rapidWave f) :
    factor M h p.1 p.2 * main S M h f p.1 p.2 =
      (fV M h p:ℂ) * (factor M h p.1 p.2 * f p.1 p.2) -
      dz (factor M h * flux S M h 1 f) p.1 p.2 -
      dx (factor M h * flux S M h 2 f) p.1 p.2 := by
  have hz : dz (factor M h * flux S M h 1 f) p.1 p.2 = _ :=
    ((factor_z hd hp.band).mul (has_dz (flux_rapid hd S 1 hf) p.1 p.2)).deriv
  have hx : dx (factor M h * flux S M h 2 f) p.1 p.2 = _ :=
    ((factor_x hd hp.band).mul (has_dx (flux_rapid hd S 2 hf) p.1 p.2)).deriv
  rw [main,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,flux_val hm hd S hp,hz,hx]
  ring

end Corner.CylinderOp
