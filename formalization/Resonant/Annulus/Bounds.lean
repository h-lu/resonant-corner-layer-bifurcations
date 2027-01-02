module
public import Resonant.Annulus.Scale
public import Resonant.Locality.Absolute
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}
open Away Reduce Folds Nonlinear RankOne
variable {R : Regime ι} {B : Base N} {Ψ : ι → Field N} {l : ι → ℝ}

def Tame (R : Regime ι) (Ψ : ι → Field N) :=
  (∀ᶠ i in R.l, ContDiff ℝ ∞ (Ψ i)) ∧
  ∀ k : ℕ, ∃ n : ℕ, ∀ᶠ i in R.l, ∀ x, R.h i^n * ‖iteratedFDeriv ℝ k (Ψ i) x‖ ≤ R.h i

lemma of_jets {Z : ι → X B} (hr : ∀ᶠ i in R.l, ContDiff ℝ ∞ (Ψ i))
    (hs : ∀ᶠ i in R.l, tsupport (Ψ i) ⊆ B.d.closed)
    (he : ∀ᶠ i in R.l, Realizes B (Ψ i) (Z i)) (hj : ∀ k, Away.Jets R false k Z) :
    Tame R Ψ := by
  refine ⟨hr,fun k => ?_⟩
  obtain ⟨A,hA,h⟩ := (hj k).spatial (hr.mono fun _ hi _ _ => hi.contDiffAt) he
  obtain ⟨n,hn⟩ := times_power hA 1
  refine ⟨n,?_⟩
  filter_upwards [hn,h,R.pos,hs] with i hn hi hp hs x
  by_cases hx : x ∈ B.d.closed
  · rw [Real.rpow_one] at hn
    exact (mul_le_mul_of_nonneg_left (hi _ hx) (pow_nonneg hp.le _)).trans hn
  have h₀ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
  rw [(h₀.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact hp.le

lemma bounded_wave (B : Base N) (hv : Calibrated v) (hl : Label B.d D)
    (hU : Reference v B.d D U) (hb : Tendsto l R.l (𝓝 0))
    (hm : ∀ᶠ i in R.l, Mode B.d (R.h i) (U (R.h i)) (l i) (Ψ i)) :
    ∃ a, Wave R v B D U U univ a l Ψ := by
  obtain ⟨a,ha,h⟩ := confine B.ok hv hl hU
  exact ⟨a,⟨hl,hU,Or.inl rfl,ha,h⟩,Eventually.of_forall fun _ => trivial,
    (hb.eventually (Iic_mem_nhds ha)).and hm⟩

lemma support_mul (hf : tsupport f ⊆ d.closed) (g : Field N) :
    tsupport (f*g) ⊆ d.closed := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply hf
  apply subset_tsupport
  exact left_ne_zero_of_mul (show f x*g x ≠ 0 from hx)

lemma first_tame (A : Frame B.d D ρ) (hl : Label B.d D) (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hw : Wave R v B D U U univ a l Ψ) :
    Tame R (fun i => A.first χ (R.h i) (Ψ i)) := by
  have h := scaled_cut B.ok hl A.outerCut A.tube
  have hf : Smooth B.d.closed A.factor := fun _ _ => h.2.contDiffAt
  have hg : Smooth B.d.closed A.gate := fun _ _ => A.inner.reg.contDiffAt
  have ht : tsupport A.gate ⊆ B.d.closed :=
    A.inner.supp.trans ((strip_domain B.ok hl A.inner.stop).trans subset_closure)
  apply of_jets (B := B) _ _ _ (fun k => ((Jets.smooth R k hg).mul (hw.jets k)).mul
    ((Jets.smooth R k hf).mul (rescale_jets R B h.1 hc hs k)))
  · filter_upwards [hw.smooth] with i hi
    obtain ⟨g,hg,he⟩ := hi
    exact A.first_reg B.ok hl hc (same_smooth B.ok hg he) _
  · exact Eventually.of_forall fun _ => support_mul (support_mul ht _) _
  filter_upwards [hw.read] with i hi x
  simp only [Frame.first,Pi.mul_apply,ContinuousMap.mul_apply,hi x,
    ← trace_eq B (fun _ _ => (rescale_reg hc h.1 (R.h i)).contDiffAt) x]
  rfl

lemma second_tame (R : Regime ι) (B : Base N) (A : Frame B.d D ρ) (hl : Label B.d D)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Tame R (fun i => A.second χ (R.h i)) := by
  have h := scaled_cut B.ok hl A.outerCut A.tube
  have hg : Smooth B.d.closed A.gate := fun _ _ => A.inner.reg.contDiffAt
  have ht : tsupport A.gate ⊆ B.d.closed :=
    A.inner.supp.trans ((strip_domain B.ok hl A.inner.stop).trans subset_closure)
  apply of_jets (B := B) _ _ _ (fun k =>
    (Jets.smooth R k hg).mul (rescale_jets R B h.1 hc hs k))
  · exact Eventually.of_forall fun _ => A.second_reg B.ok hl hc _
  · exact Eventually.of_forall fun _ => support_mul ht _
  filter_upwards with i x
  rw [Frame.second,Pi.mul_apply,ContinuousMap.mul_apply,
    ← trace_eq B (fun _ _ => (rescale_reg hc h.1 (R.h i)).contDiffAt) x]
  rfl

end Corner.Annulus
