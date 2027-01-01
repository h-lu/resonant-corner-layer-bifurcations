module
public import Resonant.GrowthJets.Algebra

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

abbrev lap (Y : ι → Field N) := fun i => Lap (Y i)

lemma Tower.envelope (h : Tower R false B Y k) :
    ∃ L > (0:ℝ), ∀ᶠ i in R.l, ∀ j ≤ k, SpatialBound (B i).d.closed (Y i) j (R.h i ^ (-L)) := by
  induction k with
  | zero =>
    obtain ⟨L,hL,he⟩ := Travel.envelope (h.bound 0 le_rfl)
    refine ⟨L,hL,?_⟩
    filter_upwards [over_iff.mp he] with i hi j hj
    exact (Nat.eq_zero_of_le_zero hj).symm ▸ hi
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih h.down
    obtain ⟨L,hL,he⟩ := Travel.envelope (h.bound (k+1) le_rfl)
    refine ⟨max C L,lt_max_of_lt_left hC,?_⟩
    filter_upwards [hc,over_iff.mp he,R.scale] with i hi he hp j hj x hx
    rcases (show j ≤ k ∨ j = k+1 by omega) with hj|rfl
    · exact (hi _ hj x hx).trans (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2
        (neg_le_neg (le_max_left ..)))
    exact (he x hx).trans (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (neg_le_neg (le_max_right ..)))

lemma Tower.gain (h : Tower R false B Y k) (hl : Tower R false B (lap Y) k)
    (hs : SmoothCompactData S) (hb : ∀ᶠ i in R.l, (B i).d ∈ S)
    (hn : ∀ᶠ i in R.l, Neumann (B i).d (Y i)) :
    Tower R false B Y (k+1) := by
  obtain ⟨K,hK,he⟩ := BoundaryJets.estimate hs k
  obtain ⟨L,_,hL⟩ := h.envelope
  obtain ⟨C,_,hC⟩ := hl.envelope
  refine ⟨h.reg,fun j hj => ?_⟩
  rcases (show j ≤ k ∨ j = k+1 by omega) with hj|rfl
  · exact h.bound j hj
  have hc := (Cost.const R K).mul ((Cost.power R (-L)).add (Cost.power R (-C)))
  refine Cost.of_le (extend hc (closed B)) (over_iff.mpr ?_)
  filter_upwards [h.reg,hb,hn,hL,hC,R.pos] with i hr hi hn h₁ h₂ hp x hx
  have ht : BoundaryJets.Input (B i).d (Y i) k (R.h i^(-L)+R.h i^(-C)) := by
    refine ⟨hr,hn,fun j hj _ hy => ?_,fun j hj _ hy => ?_⟩
    · exact (h₁ j hj _ hy).trans (le_add_of_nonneg_right (by positivity))
    exact (h₂ j hj _ hy).trans (le_add_of_nonneg_left (by positivity))
  exact (he _ hi _ _ (by positivity) ht _ hx).trans (le_abs_self _)

lemma neumann_same (hd : Geometry d) (hu : ClassicalField d u) (hw : Smooth d.closed w)
    (he : Same d u w) : Neumann d w := by
  have ht := Folds.derivative_congr hd.isOpen he (fun _ hx => (hu.1 _ hx).of_le (by decide))
    (fun _ hx => (hw _ hx).of_le (by simp))
  intro x hx n hn
  rw [← ht (frontier_subset_closure hx)]
  exact hu.2 _ hx _ hn

end Corner.GrowthJets
