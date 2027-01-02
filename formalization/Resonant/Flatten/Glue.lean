module
public import Resonant.Flatten.Frame

/-! Gluing Lipschitz functions and tangent derivatives across the flat
interface. The ball is centred at the origin of the chart. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {X : Type*}

def paste (e : E N) (f g : E N → X) (x : E N) := if height e x < 0 then g x else f x
def fold (e : E N) := paste e id (R e)

lemma paste_pos (f g : E N → X) (hx : 0 ≤ height e x) : paste e f g x = f x :=
  ite_eq_right hx.not_gt
lemma paste_neg (f g : E N → X) (hx : height e x < 0) : paste e f g x = g x := ite_eq_left hx

lemma germ_pos (f g : E N → X) (hx : 0 < height e x) : paste e f g =ᶠ[𝓝 x] f := by
  filter_upwards [(height e).continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact paste_pos _ _ hy.le

lemma germ_neg (f g : E N → X) (hx : height e x < 0) : paste e f g =ᶠ[𝓝 x] g := by
  filter_upwards [(height e).continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact paste_neg _ _ hy

lemma fold_ball (e : E N) (hx : x ∈ ball 0 r) : fold e x ∈ ball 0 r := by
  unfold fold paste
  split
  · exact (R_ball e x r).mpr hx
  · exact hx

lemma fold_even (he : ‖e‖ = 1) (x : E N) : fold e (R e x) = fold e x := by
  simp only [fold,paste,height_R he,neg_lt_zero,reflect_twice,id_eq]
  rcases lt_trichotomy (height e x) 0 with h|h|h
  · rw [ite_eq_right h.not_gt,ite_eq_left h]
  · rw [h,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _),reflect_tangent he h]
  · rw [ite_eq_left h,ite_eq_right h.not_gt]

lemma paste_lip [PseudoMetricSpace X] {f g : E N → X} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f (ball 0 r)) (hg : LipschitzOnWith L g (ball 0 r))
    (hs : ∀ z ∈ ball 0 r, height e z = 0 → f z = g z) :
    LipschitzOnWith (max K L) (paste e f g) (ball 0 r) := by
  have hf' := hf.weaken (le_max_left K L)
  have hg' := hg.weaken (le_max_right K L)
  have cross (x) (hx : x ∈ ball 0 r) (y) (hy : y ∈ ball 0 r)
      (hn : height e x < 0) (hp : 0 ≤ height e y) :
      dist (g x) (f y) ≤ (max K L : ℝ≥0) * dist x y := by
    obtain ⟨z,hz,h⟩ := (convex_segment x y (𝕜 := ℝ)).isPreconnected.intermediate_value₂
      (left_mem_segment ..) (right_mem_segment ..) (height e).continuous.continuousOn
        continuousOn_const hn.le hp
    have hm := (convex_ball (0 : E N) r).segment_subset hx hy hz
    calc
      _ ≤ dist (g x) (g z) + dist (g z) (f y) := dist_triangle _ _ _
      _ ≤ (max K L : ℝ≥0) * dist x z + (max K L : ℝ≥0) * dist z y :=
        add_le_add (hg'.dist_le_mul x hx z hm) (by rw [← hs z hm h]; exact hf'.dist_le_mul z hm y hy)
      _ = _ := by rw [← mul_add,(mem_segment_iff_wbtw.mp hz).dist_add_dist]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  unfold paste
  split_ifs with h₁ h₂ h₂
  · exact hg'.dist_le_mul x hx y hy
  · exact cross x hx y hy h₁ (le_of_not_gt h₂)
  · rw [dist_comm,dist_comm x]
    exact cross y hy x hx h₂ (le_of_not_gt h₁)
  · exact hf'.dist_le_mul x hx y hy

lemma fold_lip (he : ‖e‖ = 1) (r : ℝ) : LipschitzOnWith 1 (fold e) (ball 0 r) := by
  have h : LipschitzOnWith (max (1:ℝ≥0) 1) (fold e) (ball 0 r) :=
    paste_lip LipschitzWith.id.lipschitzOnWith (R e).lipschitzWith.lipschitzOnWith
      (fun _ _ h => (reflect_tangent he h).symm)
  simpa using h

lemma paste_line [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : E N → X} {a b : X}
    (hv : height e v = 0) (hf : HasLineDerivAt ℝ f a x v)
    (hg : HasLineDerivAt ℝ g b x v) :
    HasLineDerivAt ℝ (paste e f g) (if height e x < 0 then b else a) x v := by
  unfold HasLineDerivAt at *
  have he (t : ℝ) : height e (x + t • v) = height e x := by
    rw [map_add,map_smul,hv,smul_zero,add_zero]
  by_cases hx : height e x < 0
  · simpa only [paste,he,ite_eq_left hx] using hg
  · simpa only [paste,he,ite_eq_right hx] using hf

end Corner.Flatten
