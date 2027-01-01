module
public import Resonant.Transversality.Assembly

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


def innerSet (d : Data N) (D : Set (E N)) (R : ℝ) := strip d D (Real.sqrt R/2)

/-- Closed pointwise tests on the mean-subtracted field. Inside we compare with
the original reference. Outside we need only nonnegativity. -/
structure Screen (B : Base N) (D : Set (E N)) (U : Family N) (M : ℕ)
    (R h : ℝ) (u z : X B) : Prop where
  bound : ‖u-z‖ ≤ 2*‖gap B‖+1
  inner : ∀ x : B.d.closed, ↑x ∈ innerSet B.d D R →
    |(u-z) x - (U h x - B.d.p x)| ≤ h^M
  outer : ∀ x : B.d.closed, ↑x ∉ innerSet B.d D R → 0 ≤ (u-z) x

def linear (h : ℝ) (u z : X B) :=
  Folds.op (h^3) ((h^3) • (1:X B) - (2:ℝ) • (u-z))

/-- The true flag selects a singular solution anywhere in the window.
The false flag selects any solution at the center. -/
def bad (B : Base N) (D : Set (E N)) (U : Family N) (M : ℕ) (R s : ℝ) (σ : Bool) :=
  {z : X B | ∃ t : ℝ, |t| ≤ R^s ∧ (σ = false → t = 0) ∧
    ∃ u, Screen B D U M R (timeH R t) u z ∧
      Transversality.equation ((timeH R t)^3) u z = 0 ∧
      (σ = true → ¬ (linear (timeH R t) u z).IsInvertible)}

variable {P W : ι → X B} {T : ι → ℝ}

lemma linear_cont (ht : Tendsto T l (𝓝 h)) (hu : Tendsto W l (𝓝 u)) (hz : Tendsto P l (𝓝 z)) :
    Tendsto (fun i => linear (T i) (W i) (P i)) l (𝓝 (linear h u z)) := by
  let G := fun y : ℝ × X B × X B => linear y.1 y.2.1 y.2.2
  have hG : Continuous G := by
    unfold G linear Folds.op
    fun_prop
  have hlim := (hG.tendsto (h,u,z)).comp (ht.prodMk_nhds (hu.prodMk_nhds hz))
  exact hlim

lemma Screen.limit [l.NeBot] (ht : Tendsto T l (𝓝 h)) (hu : Tendsto W l (𝓝 u))
    (hz : Tendsto P l (𝓝 z)) (hc : ∀ x ∈ B.d.closed, ContinuousAt (fun t => U t x) h)
    (he : ∀ i, Screen B D U M R (T i) (W i) (P i)) : Screen B D U M R h u z := by
  have hd := hu.sub hz
  have hx (x : B.d.closed) : Tendsto (fun i => (W i-P i) x) l (𝓝 ((u-z) x)) :=
    (ContinuousMap.evalCLM (M := ℝ) ℝ x).continuous.continuousAt.tendsto.comp hd
  refine ⟨le_of_tendsto hd.norm (Eventually.of_forall fun i => (he i).bound),?_,?_⟩
  · intro x hi
    have ht' := ((hc x x.2).tendsto.comp ht).sub_const (B.d.p x)
    exact le_of_tendsto_of_tendsto ((hx x).sub ht').abs (ht.pow M)
      (Eventually.of_forall fun i => (he i).inner x hi)
  intro x hi
  exact ge_of_tendsto (hx x) (Eventually.of_forall fun i => (he i).outer x hi)

end Corner.Recurrence
