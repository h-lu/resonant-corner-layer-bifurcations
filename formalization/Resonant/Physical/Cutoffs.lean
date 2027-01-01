module
public import Resonant.Physical.Patch

/-! Global cutoff sequence with compact support strictly inside Ω. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace Classical
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u : Field N} {x : E N} {F : ℕ → Field N}

lemma global_patches (hd : Geometry d) (hu : ClassicalField d u) :
    ∃ F : ℕ → Field N, CutFamily d u F ∧ ∀ x ∈ frontier d.Ω, ∀ n, F n =ᶠ[𝓝 x] 0 := by
  choose! G hG he using fun x hx => patch hd hu (x := x) hx
  let U (x : E N) := {y | y ∈ frontier d.Ω → ∀ n, G x n =ᶠ[𝓝 y] 0}
  have hc : IsCompact (frontier d.Ω) :=
    hd.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s,hs,hcov⟩ := hc.elim_nhds_subcover U he
  have all (t : Finset (E N)) (ht : ∀ y ∈ t, y ∈ frontier d.Ω) :
      ∃ F : ℕ → Field N, CutFamily d u F ∧
        ∀ x ∈ frontier d.Ω, ∀ y ∈ t, x ∈ U y → ∀ n, F n =ᶠ[𝓝 x] 0 := by
    induction t using Finset.induction with
    | empty => exact ⟨1,CutFamily.one _ _,by simp⟩
    | @insert y t hy ih =>
      obtain ⟨F,hF,h⟩ := ih (fun z hz => ht z (Finset.mem_insert_of_mem hz))
      refine ⟨G y * F,(hG y (ht y (Finset.mem_insert_self ..))).mul hF,?_⟩
      intro x hx z hz hm n
      rw [Pi.mul_apply]
      rcases Finset.mem_insert.mp hz with rfl|hz
      · filter_upwards [hm hx n] with w hw
        simp [hw]
      · filter_upwards [h x hx z hz hm n] with w hw
        simp [hw]
  obtain ⟨F,hF,h⟩ := all s hs
  refine ⟨F,hF,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  exact h x hx y hy hxy

lemma cutoffs (hd : Geometry d) (hu : ClassicalField d u) :
    ∃ F : ℕ → Field N, CutFamily d u F ∧ ∀ n, HasCompactSupport (F n) ∧ tsupport (F n) ⊆ d.Ω := by
  obtain ⟨G,hG,h⟩ := global_patches hd hu
  let F (n : ℕ) := d.Ω.indicator (G n)
  have he (x) (hx : x ∈ d.Ω) (n) : F n =ᶠ[𝓝 x] G n :=
    Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ d.Ω from hd.isOpen.mem_nhds hx) fun y hy => indicator_of_mem hy _
  have hz (x) (hx : x ∉ d.Ω) (n) : F n =ᶠ[𝓝 x] 0 := by
    by_cases hc : x ∈ closure d.Ω
    · filter_upwards [h x (hd.isOpen.frontier_eq.symm ▸ ⟨hc,hx⟩) n] with y hy
      by_cases hm : y ∈ d.Ω <;> simp [F,hm,hy]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact indicator_of_notMem (fun h => hy (subset_closure h)) _
  have hs (n) : tsupport (F n) ⊆ d.Ω := fun x hx => by
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz x h n)) hx
  refine ⟨F,⟨fun n => ?_,fun n x => ?_,fun x hx => ?_,?_⟩,fun n => ⟨?_,hs n⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ d.Ω
    · exact (hG.1 n).contDiffAt.congr_of_eventuallyEq (he x hx n)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx n)
  · by_cases hx : x ∈ d.Ω
    · rw [(he x hx n).eq_of_nhds]
      exact hG.2.1 n x
    · rw [(hz x hx n).eq_of_nhds]
      simp
  · filter_upwards [hG.2.2.1 x hx] with n hn
    exact (he x hx n).trans hn
  · obtain ⟨C,hC,hb⟩ := hG.2.2.2
    refine ⟨C,hC,fun n x hx => ?_⟩
    rw [(he x hx n).fderiv_eq]
    exact hb n x hx
  · exact hd.compact.of_isClosed_subset (isClosed_tsupport _) ((hs n).trans subset_closure)

end Corner.Physical
