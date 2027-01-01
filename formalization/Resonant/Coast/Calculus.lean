module
public import Resonant.Coast.Preserve

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

variable {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F G : ℕ → E N → Z} {A : ℕ → Field N} {F₀ G₀ : E N → Z}

def All (X : ℕ → E N) (x : E N) (F : ℕ → E N → Z) (F₀ : E N → Z) :=
  ∀ k, Tracks atTop X x k F F₀

namespace All

lemma constant (X : ℕ → E N) (x : E N) (v : Z) :
    All X x (fun _ _ => v) (fun _ => v) := by
  intro k
  refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  intro j _
  by_cases h : j = 0
  · subst j
    simp only [iteratedFDeriv_zero_eq_comp]
    exact tendsto_const_nhds
  simp only [iteratedFDeriv_const_of_ne h]
  exact tendsto_const_nhds

lemma add (h : All X x F F₀) (g : All X x G G₀) : All X x (F+G) (F₀+G₀) :=
  fun k => ((h k).pair (g k)).map (v := fun z : Z × Z => z.1 + z.2) (by fun_prop)

lemma sub (h : All X x F F₀) (g : All X x G G₀) : All X x (F-G) (F₀-G₀) :=
  fun k => ((h k).pair (g k)).map (v := fun z : Z × Z => z.1 - z.2) (by fun_prop)

lemma derivative (h : All X x F F₀) :
    All X x (fun i => fderiv ℝ (F i)) (fderiv ℝ F₀) := fun k => (h (k+1)).diff

lemma apply {L : ℕ → E N → Z →L[ℝ] W} {L₀ : E N → Z →L[ℝ] W}
    (h : All X x L L₀) (g : All X x F F₀) :
    All X x (fun i z => L i z (F i z)) (fun z => L₀ z (F₀ z)) :=
  fun k => (h k).apply (g k)

lemma inv (h : All X x A q) (hh : q x ≠ 0) : All X x (fun i z => (A i z)⁻¹) (fun z => (q z)⁻¹) := by
  intro k
  have hc : ∀ t : ℝ, t ≠ 0 → ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹) t :=
    fun t ht => contDiffAt_id.inv ht
  exact (Tracks.fixed (hc _ hh) (h k).value k
    (((h k).value.eventually (isOpen_ne.mem_nhds hh)).mono fun _ ht => hc _ ht)).comp (h k)

lemma mul {A' : ℕ → Field N} (h : All X x A q) (g : All X x A' p) :
    All X x (A*A') (q*p) := fun k => (h k).mul (g k)

lemma smul (h : All X x A q) (g : All X x F F₀) :
    All X x (fun i z => A i z • F i z) (fun z => q z • F₀ z) :=
  fun k => ((h k).pair (g k)).map (v := fun z : ℝ × Z => z.1 • z.2) (by fun_prop)

lemma grad (h : All X x A q) :
    All X x (fun i => gradient (A i)) (gradient q) :=
  fun k => (h.derivative k).map (InnerProductSpace.toDual ℝ (E N)).symm.contDiff

end All

end Corner.Coast
