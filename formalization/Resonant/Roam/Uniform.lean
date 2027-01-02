module
public import Resonant.Roam.Core

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

variable (J : Sheet v S R)
include J
lemma Sheet.ref_trace_bound (hv : Calibrated v) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (traceError d (R d D h) r) j y ≤ K*h := by
  rcases S.eq_empty_or_nonempty with he|⟨d₀,h₀⟩
  · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ hp => (he ▸ hp : _ ∈ (∅ : Set (Data N))).elim⟩
  obtain ⟨χ,_,_,hb⟩ := J.book.bounds
  have hc := (hb.1.2.1 _ h₀ ∅ ⟨empty_subset _,fun _ hx => False.elim hx⟩).2.2.1
  obtain ⟨K,hK,hk⟩ := core_bound J.book.smooth hv j
  obtain ⟨b,hb₁⟩ := (isCompact_Icc (a := -d₀.r₀) (b := d₀.r₀)).exists_bound_of_continuousOn
    hc.2.1.continuous.continuousOn
  refine ⟨1+|b| * K,by positivity,?_⟩
  obtain ⟨C,hC,h⟩ := hb.2.2.2.2.2.2.1 0 j
  filter_upwards [J.smooth,h,Ioo_mem_nhdsGT (inv_pos.mpr hC)] with t ht he h' d hp D hD z hz r hr
  have hg := J.geom hp
  let V := R d D
  have hh : 0 < t := h'.1
  have ht' : C*t ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hC,one_div]
    exact h'.2.le
  let g := fun x => t*χ r * core v d D (r/t) x
  have h₁ : Around z g := (core_reg hg hv hD hz (r/t)).mono fun _ hi => contDiffAt_const.mul hi
  have h₂ := trace_around hg hz hr (f := V t) (fun _ hx => (ht _ hp _ hD).2 _ (subset_closure hx))
  apply (cov_triangle hg hz h₂ h₁ j).trans
  rw [add_mul,one_mul]
  apply add_le_add
  · have hi : covNorm d (traceError d (V t) r - g) j z ≤
        C*t^3/(t+|d.q (d.atR z r)|) := by
      simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,Pi.sub_def,g,core,innerTerm]
        using! (he _ hp D hD z hz r hr).2.1
    refine hi.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      _ = C*t*t^2 := by ring
      _ ≤ t^2 := mul_le_of_le_one_left (sq_nonneg _) ht'
      _ ≤ _ := by rw [sq]; gcongr; linarith [abs_nonneg (d.q (d.atR z r))]
  have hχ' : |χ r| ≤ |b| := by
    by_cases hu : χ r = 0
    · rw [hu,abs_zero]; exact abs_nonneg _
    rw [← Real.norm_eq_abs]
    exact (hb₁ r (Ioo_subset_Icc_self (hc.2.2.2 (subset_tsupport χ hu)))).trans (le_abs_self _)
  unfold g
  rw [norm_times,abs_mul,abs_of_pos hh,mul_assoc,mul_comm (|b| * K)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hχ' (hk _ hp _ hD z hz _)
    (Real.sqrt_nonneg _) (abs_nonneg _)) hh.le

end Corner.Roam
