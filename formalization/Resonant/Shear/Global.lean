module
public import Resonant.Shear.Exterior

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def normalized (S : Meridian.Scale) (M : Cylinder) (i j : Axis) (h : ℝ) (p : Plane) :=
  Strip.correction S M h i j p / (FlatForm.wt h i * FlatForm.wt h j)

lemma wt_pos (hh : 0 < h) (i : Axis) : 0 < FlatForm.wt h i := by
  fin_cases i
  · exact one_pos
  · exact one_pos
  exact hh

lemma unscale (S : Meridian.Scale) (M : Cylinder) (i j : Axis) (hh : 0 < h) (p : Plane) :
    Strip.correction S M h i j p =
      normalized S M i j h p * FlatForm.wt h i * FlatForm.wt h j := by
  rw [normalized,mul_assoc,div_mul_cancel₀ _ (mul_pos (wt_pos hh i) (wt_pos hh j)).ne']

lemma restore (hs : S.L.potential = v.lower) (M : Cylinder) (q : Point) (i j : Axis)
    (hh : 0 < q.h) :
    normalized S M i j q.h q.p = switch M q.h q.p.1 * change v M q i j := by
  rw [normalized,Band.restore hs M q i j,mul_assoc (_ * change _ _ _ _ _),
    mul_div_cancel_right₀ _ (mul_pos (wt_pos hh i) (wt_pos hh j)).ne']

lemma outside (hd : Strip.Valid M h) (S : Meridian.Scale) (hp : ¬ InBand h p)
    (i j : Axis) : normalized S M i j h p = 0 := by
  rw [normalized,Strip.correction,mask,hd.off (le_of_not_ge hp),zero_mul,zero_div]

def Error (k : ℕ) (F : ℝ → Strip.Field) :=
  ∃ m : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p, |F h p| ≤ C * h^k * width p^m

lemma local_error {F : ℝ → Strip.Field} (he : ∃ e, Poly e ∧ ∀ᶠ q in Band.limit,
    F q.h q.p = q.h^k * e q) (ho : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p, ¬ InBand h p → F h p = 0) :
    Error k F := by
  obtain ⟨e,⟨m,hm⟩,hh⟩ := he
  obtain ⟨C,hC,hb⟩ := hm.exists_pos
  refine ⟨m,C,hC,?_⟩
  filter_upwards [freq.mp (hb.bound.and hh),ho,self_mem_nhdsWithin] with h hi hx hp p
  have ha : 0 < h := hp
  have hw := width_pos p
  by_cases hq : InBand h p
  · obtain ⟨hd,he⟩ := hi p hq
    rw [norm_weight] at hd
    change F h p = h^k * e _ at he
    rw [he,abs_mul,abs_of_pos (pow_pos ha k),mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [hx _ hq,abs_zero]
  positivity

structure Expansion (S : Meridian.Scale) (M : Cylinder) (i j : Axis) : Prop where
  leading_bound : ∃ m : ℕ, ∃ C > 0, ∀ p, |leading M p i j| ≤ C * width p^m
  first : Error 1 (normalized S M i j)
  second : Error 2 (fun h p => normalized S M i j h p - h * switch M h p.1 * leading M p i j)


end Corner.Shear
