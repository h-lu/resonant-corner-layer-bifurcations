module
public import Resonant.Folds.Comparison

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}
variable {k : ℝ} {s : Setup B.d (fun _ => f) h 1 1} {t : Setup B.d (fun _ => g) k 1 1}


lemma minmax_le (A : Physical.Expansion s) (M : Physical.Expansion t)
    (hu : ∀ x : B.d.closed, f x = u x) (hw : ∀ x : B.d.closed, g x = w x) (i : ℕ) :
    A.val i / h^2 ≤ M.val i / k^2 + dist (pot (h^3) u) (pot (k^3) w) := by
  obtain ⟨W,hW,he⟩ := (M.minmax i).1
  rw [div_le_iff₀ (sq_pos_of_pos s.pos)]
  apply (A.minmax i).2
  refine ⟨W,hW,fun x hx => ?_⟩
  have hb := he x hx
  rw [Pi.one_apply,one_mul] at hb
  rw [Pi.one_apply,one_mul,mul_right_comm _ (h^2),← div_le_iff₀ (sq_pos_of_pos s.pos)]
  refine (Q_comparison s t hu hw x).trans ?_
  have hh := div_le_div_of_nonneg_right hb (sq_nonneg k)
  rw [mul_div_right_comm] at hh
  rw [add_mul,plain_mass s x,← plain_mass t x]
  exact add_le_add_left hh _

lemma minmax_dist (A : Physical.Expansion s) (M : Physical.Expansion t)
    (hu : ∀ x : B.d.closed, f x = u x) (hw : ∀ x : B.d.closed, g x = w x) (i : ℕ) :
    |A.val i / h^2 - M.val i / k^2| ≤ dist (pot (h^3) u) (pot (k^3) w) := by
  have h1 := minmax_le A M hu hw i
  have h2 := minmax_le M A hw hu i
  rw [dist_comm] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma counts (A : Physical.Expansion s) {S : Set ℝ} (hs : BddAbove S) (g : Field N) :
    Count (B.d.perturb g) h f S (A.val ⁻¹' S).ncard := by
  obtain ⟨e,he,hv⟩ := A.realize
  have hc := (count_iff (U := fun _ => f) _ _).mpr (A.count hs he (A.ortho_fields hv))
  exact hc

lemma occurs (A : Physical.Expansion s) (he : Level (B.d.perturb g) h f μ) :
    ∃ i, A.val i = μ := by
  obtain ⟨φ,hφ⟩ := he
  have hn : 1 ≤ (A.val ⁻¹' {μ}).ncard :=
    (counts A bddAbove_singleton g).2 ⟨fun _ => μ,fun _ => φ,fun _ => ⟨rfl,hφ⟩,
      fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  exact (Set.ncard_pos (A.finite bddAbove_singleton)).mp hn

lemma old_gap (A : Physical.Expansion s) (hc : Count (B.d.perturb g) h f {0} 1) :
    ∃ i, A.val i = 0 ∧ ∃ ε > (0:ℝ), ∀ j, j ≠ i → 3*ε < |A.val j / h^2| := by
  have hn : (A.val ⁻¹' {0}).ncard = 1 := (counts A bddAbove_singleton g).unique hc
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp hn
  have he (j) : A.val j = 0 ↔ j = i :=
    show j ∈ A.val ⁻¹' {0} ↔ j ∈ ({i} : Set ℕ) by rw [hi]
  have hh := sq_pos_of_pos s.pos
  have hev : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ j ∈ (A.val ⁻¹' Iic (h^2)) \ {i}, 3*ε < |A.val j / h^2| := by
    rw [Filter.eventually_all_finite (A.finite (bddAbove_Iic (a := h^2))).sdiff]
    intro j hj
    have hj' : 0 < |A.val j / h^2| :=
      abs_pos.mpr (div_ne_zero (mt (he j).mp hj.2) hh.ne')
    exact (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa only [Pi.mul_apply,id_eq,mul_zero] using hj'))
  have hev' : ∀ᶠ ε in 𝓝 (0:ℝ), 3*ε < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε,hε,h1,h2⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), _ from (hev'.and hev).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨i,(he i).mpr rfl,ε,hε,fun j hj => ?_⟩
  by_cases h : A.val j ≤ h^2
  · exact h2 _ ⟨h,hj⟩
  · exact (h1.trans ((one_lt_div hh).mpr (lt_of_not_ge h))).trans_le (le_abs_self _)


end Corner.Folds

