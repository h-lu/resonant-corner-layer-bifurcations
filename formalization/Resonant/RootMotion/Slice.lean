module
public import Resonant.RootMotion.Implicit

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

def zeros (F : ℝ → E k → E k) (r t : ℝ) :=
  {x | ‖x‖ ≤ r ∧ F t x = 0}

def marked (F : ℝ → E k → E k) (t : ℝ) (x : E k) (n : ℕ) :=
  ∃ j, FiniteInertia (fderiv ℝ (F t) x) n j

def simple (F : ℝ → E k → E k) (t : ℝ) (x : E k) :=
  ∃ n, FiniteInertia (fderiv ℝ (F t) x) n 0

def present (F : ℝ → E k → E k) (r : ℝ) (n : ℕ) (t : ℝ) :=
  ∃ x ∈ zeros F r t, marked F t x n

def clean (F : ℝ → E k → E k) (r t : ℝ) :=
  ∀ x ∈ zeros F r t, simple F t x

structure Slice (F : ℝ → E k → E k) (r t : ℝ) : Prop where
  smooth : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)
  inside : ∀ x ∈ zeros F r t, ‖x‖ < r
  index : ∀ x ∈ zeros F r t, ∃ n, marked F t x n

lemma Slice.compact (h : Slice F r t) : IsCompact (zeros F r t) := by
  have he : ContinuousOn (F t) (closedBall 0 r) := fun x hx =>
    ((h.smooth x (mem_closedBall_zero_iff.mp hx)).continuousAt.comp
      (f := fun x => (t,x)) (x := x) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hs := (isCompact_closedBall (0:E k) r).inter_preimage he (isClosed_singleton (x := 0))
  rwa [show zeros F r t = closedBall 0 r ∩ F t ⁻¹' {0} by
    ext y; simp only [zeros,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_setOf,
      mem_closedBall_zero_iff]]

lemma Slice.uniform (h : Slice F r t) {P : ℝ → E k → Prop}
    (he : ∀ x ∈ zeros F r t, ∀ᶠ p in 𝓝 (t,x), F p.1 p.2 = 0 → P p.1 p.2) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ zeros F r s, P s y := by
  have ht : ∀ᶠ s in 𝓝 t, ∀ y ∈ closedBall (0:E k) r, F s y = 0 → P s y := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x hx
    have hr := mem_closedBall_zero_iff.mp hx
    by_cases hz : F t x = 0
    · exact he x ⟨hr,hz⟩
    filter_upwards [(h.smooth x hr).continuousAt.eventually (eventually_ne_nhds hz)] with p hp
    exact fun h => False.elim (hp h)
  exact ht.mono fun s hs y hy => hs y (mem_closedBall_zero_iff.mpr hy.1) hy.2

lemma Slice.branch (h : Slice F r t) (hx : x ∈ zeros F r t) (hr : simple F t x) :
    ∃ γ, Branch F t x γ :=
  RootMotion.branch (h.smooth x hx.1) (injective hr.choose_spec) hx.2

lemma Slice.regular_mark (h : Slice F r t) (hx : x ∈ zeros F r t)
    (hs : simple F t x) (hn : marked F t x n) :
    ∀ᶠ p in 𝓝 (t,x), ∀ i, marked F p.1 p.2 i → i = n := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := hn
  have he := (unique hi hj).1
  filter_upwards [(partial_cont (h.smooth x hx.1)).continuousAt.eventually
    (stable hi)] with p hp l hl
  exact (hp l _ hl.choose_spec).trans he

end Corner.RootMotion
