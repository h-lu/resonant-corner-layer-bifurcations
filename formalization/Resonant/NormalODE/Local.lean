module
public import Resonant.NormalODE.Residual

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {P : Set X}

lemma Reg.restrict (h : Reg O F) (hs : P ⊆ O) : Reg P F :=
  fun x hx => h x (hs hx)

omit [NormedSpace ℝ X] in
lemma Size.restrict (h : Size O σ m F) (hs : P ⊆ O) : Size P σ m F :=
  fun K hk => h K (hk.trans hs)

lemma Rates.restrict (h : Rates O σ m F i) (hs : P ⊆ O) : Rates P σ m F i := by
  induction i generalizing F with
  | zero => exact h.size.restrict hs
  | succ i ih => exact ⟨h.size.restrict hs, fun e => ih (h.2 e)⟩

lemma Symbol.restrict (h : Symbol O σ m F) (hs : P ⊆ O) : Symbol P σ m F :=
  fun j => ⟨(h j).reg.restrict hs,fun i => ((h j).rates i).restrict hs⟩

lemma Both.restrict (h : Both O m F) (hs : P ⊆ O) : Both P m F :=
  fun _ hσ => (h _ hσ).restrict hs

lemma Positive.restrict (hp : Positive O p) (hs : P ⊆ O) : Positive P p :=
  ⟨fun x hx => hp.1 x (hs hx),fun x hx => hp.2 x (hs hx)⟩

lemma ExpansionAt.restrict {a : Series X} (h : ExpansionAt O m a F) (hs : P ⊆ O) :
    ExpansionAt P m a F := ⟨fun σ hσ k x hx => h.1 σ hσ k x (hs hx),
      fun l => (h.2 l).restrict hs⟩

variable [FiniteDimensional ℝ X]

lemma Size.localize (h : ∀ x ∈ O, ∃ P, IsOpen P ∧ x ∈ P ∧ Size P σ m F) :
    Size O σ m F := by
  intro K hk hc
  refine hc.induction_on (p := fun D =>
    ∃ C > 0, ∀ᶠ t : ℝ in atTop, ∀ x ∈ D, |F x (σ*t)| ≤ C*t^m) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos, by simp⟩
  · rintro S T hs ⟨C,hC,hb⟩
    exact ⟨C,hC,hb.mono fun _ ht _ hx => ht _ (hs hx)⟩
  · rintro S T ⟨C,hC,hb⟩ ⟨D,hD,hd⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [hb,hd,eventually_gt_atTop (0:ℝ)] with t ht h' hp x hx
    rcases hx with hx|hx
    · exact (ht _ hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (h' _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro x hx
    obtain ⟨P,hP,hx',he⟩ := h x (hk hx)
    obtain ⟨D,hD,hx'',hs⟩ := exists_compact_subset hP hx'
    exact ⟨D,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx''),he _ hs hD⟩

lemma Rates.localize (h : ∀ x ∈ O, ∃ P, IsOpen P ∧ x ∈ P ∧ Rates P σ m F i) :
    Rates O σ m F i := by
  have hb := Size.localize (O := O) (F := F) (σ := σ) (m := m) fun x hx => by
    obtain ⟨P,hP,hx',he⟩ := h x hx
    exact ⟨_,hP,hx',he.size⟩
  induction i generalizing F with
  | zero => exact hb
  | succ i ih =>
    refine ⟨hb,fun e => ih ?_ ?_⟩
    · intro x hx
      obtain ⟨P,hP,hx',he⟩ := h x hx
      exact ⟨_,hP,hx',he.2 e⟩
    · apply Size.localize
      intro x hx
      obtain ⟨P,hP,hx',he⟩ := h x hx
      exact ⟨_,hP,hx',(he.2 e).size⟩

lemma Symbol.localize (h : ∀ x ∈ O, ∃ P, IsOpen P ∧ x ∈ P ∧ Symbol P σ m F) :
    Symbol O σ m F := by
  intro j
  refine ⟨fun x hx => ?_, fun i => Rates.localize fun x hx => ?_⟩
  · obtain ⟨_,_,hx',he⟩ := h x hx
    exact (he j).reg x hx'
  · obtain ⟨_,hP,hx',he⟩ := h x hx
    exact ⟨_,hP,hx',(he j).rates i⟩

lemma Symbol.agree_local (h : Symbol O σ m F) (ho : IsOpen O) (hσ : Side σ)
    (hg : Reg O G) (he : ∀ K ⊆ O, IsCompact K → Agree K σ F G) : Symbol O σ m G := by
  apply Symbol.localize
  intro x hx
  obtain ⟨K,hK,hx',hk⟩ := exists_compact_subset ho hx
  have hs := interior_subset.trans hk
  refine ⟨_,isOpen_interior,hx',(h.restrict hs).agree isOpen_interior hσ (hg.restrict hs) ?_⟩
  exact (he K hk hK).mono fun t ht _ hy => ht _ (interior_subset hy)

end Corner.NormalODE
