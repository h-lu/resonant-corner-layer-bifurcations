module
public import Resonant.Locality.Matching

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma sample_of {p₀ : X B} (he : ContinuousOn u B.d.closed) (hv : Realizes B u p₀) :
    sample B u = p₀ := ContinuousMap.ext fun x => (read_sample B he x).symm.trans (hv x)

lemma zero_near (hf : tsupport f ⊆ Ω) (hx : x ∉ Ω) (g : Field N) :
    f*g =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hf h))] with y hy
  simp [hy]

lemma transfer_classical (B' : Base N) (hf : ContDiff ℝ ∞ f)
    (h₁ : tsupport f ⊆ Ω) (h₂ : tsupport f ⊆ B'.d.Ω) (hg : Smooth Ω g) :
    ContDiff ℝ ∞ (f*g) ∧ ClassicalField B'.d (f*g) := by
  have ht : ContDiff ℝ ∞ (f*g) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact hf.contDiffAt.mul (hg _ hx)
    exact contDiffAt_const.congr_of_eventuallyEq (zero_near h₁ hx g)
  refine ⟨ht,fun _ _ => ht.contDiffAt.of_le (by simp),?_⟩
  intro x hx y hy
  rw [B'.ok.isOpen.frontier_eq] at hx
  rw [(zero_near h₂ hx.2 g).fderiv_eq]
  simp

lemma RegularSet.global (h : RegularSet B R Y) (hs : ∀ᶠ i in R.l, ContDiff ℝ ∞ (Y i))
    (he : ∀ᶠ i in R.l, ∀ x ∉ B.d.Ω, Y i =ᶠ[𝓝 x] 0) (B' : Base N) : RegularSet B' R Y := by
  have hsm (C : Base N) : ∀ᶠ i in R.l, Smooth C.d.closed (Y i) :=
    hs.mono fun _ hi _ _ => hi.contDiffAt
  have hh (C : Base N) : ∀ᶠ i in R.l, Realizes C (Y i) (sample C (Y i)) :=
    hs.mono fun _ hi => read_sample C hi.continuous.continuousOn
  refine ⟨(hsm B').mono fun _ hi => ⟨_,hi,fun _ _ => rfl⟩,
    Jets.of_spatial (hsm B') (hh B') ?_⟩
  intro k
  obtain ⟨A,hA,ha⟩ := (h.2 k).spatial (hsm B) (hh B)
  obtain ⟨y,hy⟩ := B.ok.interior_nonempty
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,he] with i hi he x hx
  by_cases hx' : x ∈ B.d.Ω
  · exact hi _ (subset_closure hx')
  rw [((he _ hx').iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
  exact (norm_nonneg _).trans (hi _ (subset_closure hy))

lemma Wave.transfer (M : Wave R v B D U F S a α Y) (hf : SliceCut B.d D b c f)
    (h₂ : tsupport f ⊆ B'.d.Ω) : RegularSet B' R (fun i => f*Y i) := by
  have h₁ := hf.support M.site.label
  exact (M.reg.mul (f := f) fun _ _ => hf.reg.contDiffAt).global
    (M.reg.int.mono fun _ hi => (transfer_classical B' hf.reg h₁ h₂ hi).1)
    (Eventually.of_forall fun _ _ hx => zero_near h₁ hx _) _

end Corner.Locality
