module
public import Resonant.Velocity.Diagonal

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
open Virial Counting
variable {l : ℝ}
def secondMoment (d : Data N) (h : ℝ) (ψ : Field N) :=
  ∫ x in d.Ω, weight d h x ^ 2 * ψ x ^ 2

lemma projected_moment (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cutoff χ d.r₀ a) (hb : Scales d B) (hh : 0 < h)
    (hl : ∀ y ∈ d.surface, 1/2 ≤ amount v d χ h y) (hm : Mode d h w l ψ) :
    secondMoment d h (Compression.project T D v χ h ψ) ≤
      2 * Major.cost v (fun t => envelope B t ^ 2) := by
  have hf := compressed_cont hv hd hD hc.cut hh hm.1
  have hn := (contracted hv hd T hD hc.cut hh hm.1).trans_eq hm.2.1
  have he := diagonal_eq hv hd T hD hc.cut hh
    (fun _ hy => compressed_reg hv hd hc.cut (hD.1 hy) hh hm.1)
    (show ContinuousOn (fun x => weight d h x ^ 2) d.closed from (weight_cont hd h).pow 2)
  rw [secondMoment,Compression.project,he.2]
  exact (le_abs_self _).trans (average_test hd hD hf hn
    (mul_nonneg (by norm_num) (((envelope_major hb.pos).pow 2).nonneg v))
    (fun _ hy => weight_average hv hd (hD.1 hy) hc hh (hl _ (hD.1 hy)) hb))

def multiplier (d : Data N) (U : Family N) (h l : ℝ) (x : E N) :=
  modifier d U h x + 2*l

lemma mult_cont (hu : Virial.Control d U c C A h) (l : ℝ) :
    ContinuousOn (multiplier d U h l) d.closed := (mod_cont hu).add continuousOn_const

lemma difference (hv : Calibrated v) (hu : Virial.Control d U c C A h)
    (hy : y ∈ d.surface) (hc : Cut χ d.r₀) (l : ℝ) :
    average v d χ h y (fun t => multiplier d U h l (d.atR y t)) - 2*(alpha v d y+l) =
      average v d χ h y (centered v d U h y) := by
  have h₁ := (Tube.jac_cont d y).continuousOn.mul ((atom_cont hv hu.geom hc hu.pos hy).pow 2)
  have hi : IntegrableOn (fun t => jac d y t * atom v d χ h y t ^ 2 *
      multiplier d U h l (d.atR y t)) (window d) :=
    (h₁.mul (radial_cont hu.geom hy (mult_cont hu l))).integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun t => jac d y t * atom v d χ h y t ^ 2) (window d) :=
    h₁.integrableOn_compact isCompact_Icc
  have he := congrArg (· * (2*(alpha v d y+l))) (Compression.unit hv hu.geom hc hu.pos hy)
  rw [one_mul,← integral_mul_const] at he
  rw [average,← he,← integral_sub hi (hj.mul_const _),average]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [centered,multiplier]
  ring

lemma projected_speed (hv : Calibrated v) (T : Collar d) (hD : Label d D)
    (hu : Virial.Control d U c C A h) (hc : Cut χ d.r₀) (hm : Mode d h (U h) l ψ)
    (hL : 0 ≤ L) (he : ∀ y ∈ D, |average v d χ h y (centered v d U h y)| ≤ L*h) :
    let f := compressed v d χ h ψ
    let P := Compression.project T D v χ h ψ
    |(∫ x in d.Ω, multiplier d U h l x * P x ^ 2) -
      2*(∫ y in D, (alpha v d y+l) * f y ^ 2 ∂area N)| ≤ L*h := by
  have hf := compressed_cont hv hu.geom hD hc hu.pos hm.1
  have hn := (contracted hv hu.geom T hD hc hu.pos hm.1).trans_eq hm.2.1
  obtain ⟨hi,hj⟩ := diagonal_eq hv hu.geom T hD hc hu.pos
    (fun _ hy => compressed_reg hv hu.geom hc (hD.1 hy) hu.pos hm.1) (mult_cont hu l)
  have hk : IntegrableOn (fun y => (alpha v d y+l) * compressed v d χ h ψ y ^ 2) D (area N) :=
    surface_int hu.geom hD (((Passage.alpha_cont v hu.geom hD).add
    (continuousOn_const (c := l))).mul (hf.pow 2))
  dsimp only [Compression.project]
  rw [hj,← integral_const_mul,← integral_sub hi (hk.const_mul 2)]
  refine le_trans (le_of_eq (congrArg abs ?_))
    (average_test hu.geom hD hf hn (mul_nonneg hL hu.pos.le) he)
  apply setIntegral_congr_fun (Locality.label_compact hu.geom hD).measurableSet
  intro y hy
  simp only [diagonal,← difference hv hu (hD.1 hy) hc l]
  ring


end Corner.Velocity
