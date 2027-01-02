module
public import Resonant.ShapeRead.Pointwise

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}
variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a : X} {r : Y} {d : V}
  {F : X × Y → Z} {A : V → X × Y → Z} {g : ι → X × Y → Z}

lemma norm_continuous {D : X → Y → Z}
    (h : ContDiffAt ℝ ∞ (Function.uncurry D) (a,r)) (i : ℕ) :
    ContinuousAt (fun p => ‖iteratedFDeriv ℝ i (D p) r‖) a := by
  induction i generalizing Z with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact (h.continuousAt.comp (f := fun p => (p,r))
      (continuousAt_id.prodMk continuousAt_const)).norm
  | succ i ih =>
    have he : ContDiffAt ℝ ∞ (Function.uncurry (fun p => fderiv ℝ (D p))) (a,r) := by
      have ht := h.comp (f := fun p : (X × Y) × Y => (p.1.1,p.2)) ((a,r),r)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      exact ContDiffAt.fderiv (f := fun p : X × Y => D p.1) ht contDiffAt_snd (by simp)
    simp only [← norm_iteratedFDeriv_fderiv]
    exact ih he

lemma size_continuous {D : X → Hub → H}
    (h : ContDiffAt ℝ ∞ (Function.uncurry D) (a,0)) (i j k l : ℕ) :
    ContinuousAt (fun p => size (D p) i j k l) a := by
  have ht (m : ℕ) := norm_continuous (D := fun x => form (D x) m k l) (r := 0)
    (family_form h m k l) i
  exact continuousAt_const.mul ((continuousAt_const.mul (ht 0)).add
    (continuousAt_const.mul (ht j)))

theorem uniform {D : X → Hub → H} {K : Set X} (hk : IsCompact K)
    (h : ∀ p ∈ K, ContDiffAt ℝ ∞ (Function.uncurry D) (p,0)) (i j k l : ℕ) :
    ∃ C > 0, ∀ p ∈ K, size (D p) i j k l ≤ C := by
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn
    (f := fun p => size (D p) i j k l)
    (fun p hp => (size_continuous (h p hp) i j k l).continuousWithinAt)
  exact ⟨max 1 c,lt_max_of_lt_left one_pos,fun p hp =>
    (Real.le_norm_self _).trans ((hc p hp).trans (le_max_right ..))⟩

theorem size_cost {D : ι → Hub → H}
    (h : ∀ n, Mixed.Path R (fun _ => 0) b n D) (i j k l : ℕ) :
    Cost R b (fun p => size (D p) i j k l) := by
  have ht (m : ℕ) := (Isolate.norm_cost ((form_path h m k l i).iterated i le_rfl)).mul_left
    (Cost.const R bound)
  exact ((ht 0).add (ht j)).mul_left (Cost.const R (2^j:ℝ))

end Corner.ShapeRead
