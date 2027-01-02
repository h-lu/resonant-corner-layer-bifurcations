module
public import Resonant.NormalODE.Parameters

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}
    {O K P : Set (E N × X)} {z : E N × X} {σ t : ℝ} {m : ℤ} {π : E N → E N}
    {D : Set (E N)} {v : Normal} {κ : E N × X → ℝ}


def TubeFacts (d : Data N) (D : Set (E N)) (π : E N → E N) :=
  ∀ y ∈ d.surface, π y = y ∧ ∀ᶠ x in 𝓝 y,
    ContDiffAt ℝ ∞ d.normal x ∧ ContDiffAt ℝ ∞ π x ∧ π x ∈ d.surface ∧
    (∀ e, project d (π x) (fderiv ℝ π x e) = fderiv ℝ π x e) ∧ (π x ∈ D ↔ y ∈ D)

lemma TubeFacts.lift (h : TubeFacts d D π) (ho : IsOpen O) :
    ∃ P, SurfaceLift d D π O P := by
  let Q := {z : E N × X | z ∈ O ∧ foot π z ∈ overSurface d O ∧
    ContDiffAt ℝ ∞ d.normal z.1 ∧ ContDiffAt ℝ ∞ π z.1 ∧
    (∀ e, project d (π z.1) (fderiv ℝ π z.1 e) = fderiv ℝ π z.1 e)}
  let S : Set (E N × X) := below π D
  let P := interior (Q ∩ S) ∪ interior (Q \ S)
  have hp : IsOpen P := isOpen_interior.union isOpen_interior
  have hs : P ⊆ Q := by
    rintro z (hz|hz) <;> exact (interior_subset hz).1
  have ht : overSurface d O ⊆ P := by
    intro z hz
    have hy := h _ hz.2
    have hf : ContDiffAt ℝ ∞ (foot π : E N × X → E N × X) z :=
      (hy.2.self_of_nhds.2.1.comp (f := Prod.fst) z contDiffAt_fst).prodMk contDiffAt_snd
    have he : foot π z = z := Prod.ext hy.1 rfl
    have hn : ∀ᶠ w in 𝓝 z, w ∈ Q ∧ (w ∈ S ↔ z.1 ∈ D) := by
      filter_upwards [ho.eventually_mem hz.1, hf.continuousAt.eventually
        (ho.eventually_mem (show foot π z ∈ O by rw [he]; exact hz.1)),
        continuousAt_fst.eventually hy.2] with w hw hw' h'
      exact ⟨⟨hw,⟨hw',h'.2.2.1⟩,h'.1,h'.2.1,h'.2.2.2.1⟩,h'.2.2.2.2⟩
    by_cases hD : z.1 ∈ D
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hn.mono fun _ hh => ⟨hh.1,hh.2.mpr hD⟩))
    exact Or.inr (mem_interior_iff_mem_nhds.mpr (hn.mono fun _ hh => ⟨hh.1,mt hh.2.mp hD⟩))
  have he : Split P S := by
    have hy : P ∩ S = interior (Q ∩ S) := by
      ext z
      exact ⟨fun hz => hz.1.elim id (fun h => False.elim ((interior_subset h).2 hz.2)),
        fun hz => ⟨Or.inl hz,(interior_subset hz).2⟩⟩
    have hn : P \ S = interior (Q \ S) := by
      ext z
      exact ⟨fun hz => hz.1.elim (fun h => False.elim (hz.2 (interior_subset h).2)) id,
        fun hz => ⟨Or.inr hz,(interior_subset hz).2⟩⟩
    exact ⟨hy.symm ▸ isOpen_interior,hn.symm ▸ isOpen_interior⟩
  exact ⟨P,⟨⟨hp,fun _ hz => (hs hz).2.1,fun _ hz => (hs hz).2.2.2.1,
    fun _ hz => (h _ (hs hz).2.1.2).2.self_of_nhds.1,fun _ hz => (hs hz).2.2.2.2⟩,
    ⟨hp,fun _ hz => (hs hz).2.2.1⟩,fun _ hz => (hs hz).1,ht,
    fun _ hz => (h _ hz.2).1,he⟩⟩

lemma TubeFacts.solve (h : TubeFacts d D π) (hr : Roots) (hv : Calibrated v) :
    SmoothNormalParameters v d D := by
  intro X _ _ _ O ho κ hk
  obtain ⟨P,hP⟩ := h.lift ho
  exact hP.solve hr hv hk

end Corner.NormalODE
