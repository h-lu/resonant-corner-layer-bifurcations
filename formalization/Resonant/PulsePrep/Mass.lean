module
public import Resonant.PulsePrep.Start

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}

def meanSq (d : Data N) (g ψ : Field N) := ∫ x in d.Ω, g x * ψ x ^ 2

lemma mass_int (hd : Geometry d) (hψ : ClassicalField d ψ) :
    IntegrableOn (fun x => ψ x ^ 2) d.Ω :=
  Counting.int hd ((Counting.cont hψ).pow 2)

lemma sq_int (hd : Geometry d) (hψ : ClassicalField d ψ) (hg : ContinuousOn g d.closed) :
    IntegrableOn (fun x => g x * ψ x ^ 2) d.Ω :=
  Counting.int hd (hg.mul ((Counting.cont hψ).pow 2))

lemma center (hd : Geometry d) {b : ℝ} (hm : Mode d h f b ψ) (hg : ContinuousOn g d.closed)
    (a : ℝ) :
    meanSq d (fun x => g x - a) ψ = meanSq d g ψ - a := by
  simp only [meanSq,sub_mul,integral_sub (sq_int hd hm.1 hg) ((mass_int hd hm.1).const_mul a),
    integral_const_mul,Counting.normalized hm,mul_one]

lemma difference (hd : Geometry d) (hh : 0 < h) (hψ : ClassicalField d ψ)
    (hf : ClassicalField d f) (hg : ContinuousOn g d.closed) (hc : 0 ≤ C) (hb : SupLE d g C) :
    |meanSq d g ψ - meanSq d g f| ≤ C * (h*(Pairing d ψ ψ + Pairing d f f)
      + h⁻¹ * Pairing d (ψ-f) (ψ-f)) := by
  have h₁ := mass_int hd hψ
  have h₂ := mass_int hd hf
  have h₃ : IntegrableOn (fun x => (ψ x - f x)^2) d.Ω :=
    Counting.int hd (((Counting.cont hψ).sub (Counting.cont hf)).pow 2)
  have h₄ : IntegrableOn (fun x => ψ x^2 + f x^2) d.Ω := h₁.add h₂
  have hi := ((h₄.const_mul h).add (h₃.const_mul h⁻¹)).const_mul C
  rw [meanSq,meanSq,← integral_sub (sq_int hd hψ hg) (sq_int hd hf hg),← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hi ?_) ?_
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    simpa only [Pi.add_apply,Real.norm_eq_abs,one_pow,one_mul] using
      sub_estimate (x := ψ x) (y := f x) (z := g x) (r := 1) hh hc
        (by simpa using hb x (subset_closure hx))
  simp only [Pi.add_apply,integral_const_mul,integral_add (h₄.const_mul h)
    (h₃.const_mul h⁻¹),integral_add h₁ h₂]
  simp only [Pairing,Pi.sub_apply,sq,le_refl]

lemma replace (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hm : Mode d h (U h) b ψ)
    (hg : ContinuousOn g d.closed) (hC : 0 ≤ C) (hb : SupLE d g C)
    (he : Pairing d (rest T D v χ h ψ) (rest T D v χ h ψ) ≤ L*h^2) :
    |meanSq d g ψ - meanSq d g (Compression.project T D v χ h ψ)| ≤ C*(2+L)*h := by
  have hi := difference hd hh hm.1 (project_reg hv hd T hl hc hh hm.1) hg hC hb
  have hf := fun y (hy : y ∈ D) => compressed_reg hv hd hc (hl.1 hy) hh hm.1
  have ht : Pairing d (Compression.project T D v χ h ψ) (Compression.project T D v χ h ψ) ≤ 1 :=
    (isometry hv hd T hl hc hh hf hf).le.trans ((contracted hv hd T hl hc hh hm.1).trans_eq hm.2.1)
  refine hi.trans ?_
  rw [hm.2.1]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hh.le)
    (mul_le_mul_of_nonneg_left he (inv_pos.mpr hh).le)) hC).trans_eq ?_
  field_simp
  ring


end Corner.PulsePrep
