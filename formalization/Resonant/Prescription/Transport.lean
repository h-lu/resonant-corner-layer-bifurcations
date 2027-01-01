module
public import Resonant.Prescription.Scale

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


variable {F : ℝ → ℂ → ℂ}

lemma scaled_slice {w : ℝ → Field N} {P Q : ℝ → Prop} (hb : 0 < b)
    (he : ∀ x, P (b*x) ↔ Q x) (hu : ExactSlice d D B M θ H P w) :
    ExactSlice d D B M θ H Q (fun x => w (b*x)) := by
  refine ⟨fun x hx => hu.1 _ ((he x).mpr hx),fun u hx => ?_⟩
  obtain ⟨y,⟨hy,hw⟩,h⟩ := hu.2 u hx
  have hz : b*(y/b) = y := mul_div_cancel₀ _ hb.ne'
  refine ⟨y/b,⟨(he _).mp (hz.symm ▸ hy),by simpa only [hz] using hw⟩,fun x hx => ?_⟩
  exact mul_left_cancel₀ hb.ne' ((h _ ⟨(he _).mpr hx.1,hx.2⟩).trans hz.symm)

lemma scaled_inertia {u : Field N} (hb : 0 < b) (hi : SignedInertia d H u n (b*x)) :
    SignedInertia d H u n x := by
  have hne : b*x < 0 ↔ x < 0 := by simpa using (mul_lt_mul_iff_right₀ hb (b := x) (c := 0))
  simpa only [SignedInertia,hne,mul_eq_zero,hb.ne',false_or] using hi

namespace Scale
variable (h : Scale χ r a c η δ ε)
include h

lemma level (ht : |t| ≤ r) (hr : Readout χ F R t) (he : RootEstimates d H t L ε χ)
    (hx : root c η δ t x) :
    (chart χ F R c η δ).level t x = χ.μ t (multiplier χ c η δ t * x) := by
  have hy := (h.root_iff ht).mpr hx
  have hf := hr.average hy
  have hs := (h.regular _ ht).2.1
  have hd := signed_difference he hy hs
  have hv : 4 * (multiplier χ c η δ t * x) / Real.sqrt (χ.s t) =
      4 * Real.sqrt (coefficient χ c η δ t) * x := by
    unfold multiplier
    field_simp
  rw [hv] at hd
  change mid R F χ.m t + 2 * Real.sqrt (coefficient χ c η δ t) * x = _
  linarith only [hd,hf]

lemma transport (ht : |t| ≤ r) (hr : Readout χ F R t) (he : RootEstimates d H t L ε χ)
    (hx : root c η δ t x) :
    let P := chart χ F R c η δ
    let μ := P.level t x
    OnlyLevel d (timeH H t) (P.lift t x) (H^L/3) μ ∧
      |μ - 2*a*x| ≤ accuracy a ε * |x| ∧ (x ≠ 0 → 0 < μ*x) := by
  obtain ⟨hv,hu,hp⟩ := he.1 _ ((h.root_iff ht).mpr hx)
  dsimp only
  rw [h.level ht hr he hx]
  refine ⟨hv,price h.speed h.nonneg h.small (h.mpos ht) (h.error ht) hu,fun hn => ?_⟩
  have hq := hp (mul_ne_zero (h.mpos ht).ne' hn)
  rw [mul_left_comm] at hq
  exact pos_of_mul_pos_right hq (h.mpos ht).le

end Scale

end Corner.Prescription
