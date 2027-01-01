module
public import Resonant.RayPath.Eikonal

@[expose] public noncomputable section
namespace Corner.WavePhase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K U : Set X} {f : X → Y}

lemma cutoff (hk : IsCompact K) (hu : ∀ x ∈ K, U ∈ 𝓝 x) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨O,ho,hO,hc⟩ := exists_isOpen_superset_and_isCompact_closure hk
  obtain ⟨V,hv,hV,hi⟩ := hk.exists_isOpen_closure_subset
    (show U ∩ O ∈ 𝓝ˢ K from mem_nhdsSet_iff_forall.mpr
      fun x hx => inter_mem (hu x hx) (ho.mem_nhds (hO hx)))
  obtain ⟨W,hw,hW,hj⟩ := hk.exists_isOpen_closure_subset (hv.mem_nhdsSet.mpr hV)
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure hj
  have ht : tsupport χ = closure V := by rw [tsupport,he]
  refine ⟨χ,hχ,ht.symm ▸ hc.of_isClosed_subset isClosed_closure
    (hi.trans (inter_subset_right.trans subset_closure)),by rw [ht]; exact hi.trans inter_subset_left,?_⟩
  intro x hx
  filter_upwards [hw.mem_nhds (hW hx)] with y hy
  exact (h₁ y).mp (subset_closure hy)

lemma extend (hk : IsCompact K) (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hχ,hc,ht,h₁⟩ := cutoff hk (U := {x | ContDiffAt ℝ ∞ f x}) hf
  refine ⟨fun x => χ x • f x,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.smul (ht hx)
    apply (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]
  · refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx => ?_)
    intro hz
    apply hx
    change χ x • f x = 0
    rw [show χ x = 0 from hz,zero_smul]
  intro x hx
  filter_upwards [h₁ x hx] with y hy
  simp [hy]

end

end Corner.WavePhase
