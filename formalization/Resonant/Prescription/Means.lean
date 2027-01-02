module
public import Resonant.Prescription.Offset

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

open Physical Folds Reduce Crossing Away Isolate Locality
variable {E₁ E₂ : Base N} {u w₁ w₂ : Field N} {H₀ : ℕ → ℝ} {C : ℝ}
  {A₀ : Past N} {W : Refs N} {Y : Set (Field N)} {γ : ℝ} {I : ℕ → ℕ}

variable {g₁ g₂ : Field N}

lemma cov_mean (d : Data N) (p f : Field N) (j : ℕ) :
    cov (d.mean p) f j = cov d f j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext y v
    simp only [cov,ih]
    rfl

lemma covNorm_mean (d : Data N) (p f : Field N) (j : ℕ) :
    covNorm (d.mean p) f j = covNorm d f j := by
  funext y
  simp only [covNorm,cov_mean]

lemma layer_mean (hd : Geometry d) (hg : Same d g₁ g₂)
    (hl : Layer (d.mean g₁) D B M θ H u) :
    Layer (d.mean g₂) D B M θ H u := by
  obtain ⟨hD,⟨⟨hH,hc,hs⟩,hb,hM,ht,hu⟩,h₁,h₂⟩ := hl
  refine ⟨hD,⟨⟨hH,hc,fun x hx => ?_⟩,hb,hM,fun y hy r hr j hj => ?_,fun x hx => ?_⟩,
    fun y hy => ?_,fun y hy => ?_⟩
  · simpa only [F,Data.mean,hg (subset_closure hx)] using hs x hx
  · have he : traceError (d.mean g₂) u r =ᶠ[𝓝 y] traceError (d.mean g₁) u r := by
      filter_upwards [(Zoom.at_reg hd hy r).self_of_nhds.continuousAt.eventually
        (hd.isOpen.eventually_mem (Zoom.in_tube hd hy hr))] with z hz
      change u (d.atR z r) - g₂ (d.atR z r) - _ = u (d.atR z r) - g₁ (d.atR z r) - _
      rw [hg (subset_closure hz)]
      rfl
    have h : covNorm d (traceError (d.mean g₂) u r) j y =
        covNorm d (traceError (d.mean g₁) u r) j y := by simp only [covNorm,Zoom.cov_congr d he]
    rw [covNorm_mean,h,← covNorm_mean d g₁]
    exact ht y hy r hr j hj
  · simpa only [Data.mean,Data.m,hg hx.1] using hu x hx
  · exact (h₁ _ hy).trans_eq (hg (hD.1 hy).1)
  exact (hg hy.1.1).symm.trans_lt (h₂ _ hy)

lemma level_mean (hg : Same d g₁ g₂) (hu : Same d u w₁) (hl : Level (d.mean g₁) H u a) :
    Level (d.mean g₂) H w₁ a := by
  obtain ⟨φ,hφ,hn,he⟩ := hl
  refine ⟨φ,hφ,hn,fun x hx => ?_⟩
  simpa only [P,Lin,Data.mean,hg (subset_closure hx),hu (subset_closure hx)] using he x hx

lemma nearest_mean (hg : Same d g₁ g₂) (hu : Same d u w₁)
    (ha : Nearest (d.mean g₁) H u a) (hb : Nearest (d.mean g₂) H w₁ b) : a = b := by
  by_contra! hn
  exact (hb.2.2 a (level_mean hg hu ha.1) hn).not_ge
    (ha.2.2 b (level_mean (EqOn.symm hg) (EqOn.symm hu) hb.1) hn.symm).le

end Corner.Prescription
