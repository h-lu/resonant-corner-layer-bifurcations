module
public import Resonant.Variation.Algebra

/-! Time derivatives on one fixed contour at one fixed index.
The neighborhood and the bound at this stage can depend on derivative order. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}

lemma smooth_iter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
    (hs : ContDiffAt ℝ ∞ u t) (k : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv k u) t := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp : (∞:ℕ∞ω)+1 ≤ ∞)

lemma cast_smooth (hs : ContDiffAt ℝ ∞ m t) : ContDiffAt ℝ ∞ (fun u => (m u : ℂ)) t :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp t hs

lemma cast_iter (hi : IsOpen I) (hs : ∀ t ∈ I, ContDiffAt ℝ ∞ m t) (k : ℕ) :
    EqOn (iteratedDeriv k (fun u => (m u : ℂ))) (fun u => Complex.ofReal (iteratedDeriv k m u)) I := by
  induction k with
  | zero => simp [EqOn]
  | succ k ih =>
    intro u hu
    simp only [iteratedDeriv_succ]
    exact ((((smooth_iter (hs u hu) k).differentiableAt (by simp)).hasDerivAt.ofReal_comp).congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hi.mem_nhds hu))).deriv

abbrev patch (I : Set ℝ) := Filter.principal (I ×ˢ angles)

def Regular (I : Set ℝ) (f : ℝ × ℝ → ℂ) :=
  ∀ t ∈ I, ContinuousOn (fun θ => f (t,θ)) angles ∧
    ∃ B : ℝ, ∀ᶠ u in 𝓝 t, ∀ θ ∈ angles, ‖f (u,θ)‖ ≤ B

lemma regular_rules (hi : IsOpen I) : Rules (patch I) (Regular I) := by
  constructor
  · intro f g hf he t ht
    have h := eventually_principal.mp he
    obtain ⟨hc,B,hb⟩ := hf t ht
    refine ⟨hc.congr fun θ hθ => (h (t,θ) ⟨ht,hθ⟩).symm, B, ?_⟩
    filter_upwards [hb,hi.mem_nhds ht] with u hu hui θ hθ
    rw [← h (u,θ) ⟨hui,hθ⟩]
    exact hu θ hθ
  · intro c t _
    exact ⟨continuousOn_const,‖c‖,Eventually.of_forall fun _ _ _ => le_rfl⟩
  · intro f g hf hg t ht
    obtain ⟨hc,B,hb⟩ := hf t ht
    obtain ⟨hd,D,he⟩ := hg t ht
    refine ⟨hc.add hd,B+D,?_⟩
    filter_upwards [hb,he] with u hu hv θ hθ
    exact (norm_add_le ..).trans (add_le_add (hu θ hθ) (hv θ hθ))
  · intro f g hf hg t ht
    obtain ⟨hc,B,hb⟩ := hf t ht
    obtain ⟨hd,D,he⟩ := hg t ht
    refine ⟨hc.mul hd,B*D,?_⟩
    filter_upwards [hb,he] with u hu hv θ hθ
    rw [norm_mul]
    exact mul_le_mul (hu θ hθ) (hv θ hθ) (norm_nonneg _) ((norm_nonneg _).trans (hu θ hθ))

lemma point_mem (hr : 0 < r) (θ) : point r θ ∈ closedBall 0 r := by
  rw [mem_closedBall,dist_zero_right,point_norm hr]

lemma on_contour (hs : Strip F I R) (hr : 0 < r) (hsr : r < R) :
    Tower (patch I) (Regular I) Prod.fst (fun x t => F t (point r x.2)) := by
  refine ⟨eventually_principal.mpr fun x hx =>
    hs.smooth _ hx.1 _ (closedBall_subset_ball hsr (point_mem hr x.2)),?_⟩
  intro k t ht
  have p := hs.jets k
  obtain ⟨d,hd,M,hM⟩ := p.bound t ht r hsr
  refine ⟨((p.holo t ht).continuousOn.comp_continuous (point_cont r)
    (fun θ => closedBall_subset_ball hsr (point_mem hr θ))).continuousOn,M,?_⟩
  filter_upwards [closedBall_mem_nhds t hd] with u hu θ _
  exact hM u hu _ (point_mem hr _)

lemma regular_single {u : ℝ → ℂ} (h : ∀ t ∈ I, ContDiffAt ℝ ∞ u t) :
    Tower (patch I) (Regular I) Prod.fst (fun _ => u) := by
  refine ⟨eventually_principal.mpr fun x hx => h _ hx.1,?_⟩
  intro k t ht
  refine ⟨continuousOn_const (c := iteratedDeriv k u t),‖iteratedDeriv k u t‖+1,?_⟩
  filter_upwards [((smooth_iter (h t ht) k).continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one _)))] with w hw θ _
  exact le_of_lt hw

lemma den_lower (hr : 0 < r) (hm : |m t| < r^2/2) (θ) :
    r^2/2 ≤ ‖point r θ^2 + (m t : ℂ)‖ := by
  have h := norm_sub_norm_le (point r θ ^ 2) (-(m t : ℂ))
  rw [sub_neg_eq_add,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_pow,point_norm hr] at h
  linarith

lemma den_lower_ne (hr : 0 < r) (hm : |m t| < r^2/2) (θ) :
    point r θ^2 + (m t : ℂ) ≠ 0 :=
  norm_pos_iff.mp ((by positivity : 0 < r^2/2).trans_le (den_lower hr hm θ))

def integrand (F : ℝ → ℂ → ℂ) (m : Line) (r : ℝ) (θ t : ℝ) :=
  (4*π:ℂ)⁻¹ * (point r θ * (point r θ^2 + (m t : ℂ))⁻¹ * F t (point r θ))

lemma regular_contour (hs : Strip F I R) (hr : 0 < r) (hsr : r < R)
    (hsmooth : ∀ t ∈ I, ContDiffAt ℝ ∞ m t) (hm : ∀ t ∈ I, |m t| < r^2/2) :
    Tower (patch I) (Regular I) Prod.fst (fun x => integrand F m r x.2) := by
  have a := regular_rules hs.op
  have hpoint : Regular I (fun x => point r x.2) :=
    fun _ _ => ⟨(point_cont _).continuousOn,r,Eventually.of_forall fun _ θ _ => (point_norm hr θ).le⟩
  have hsq : Regular I (fun x => point r x.2 ^ 2) := by
    simpa only [sq] using a.mul hpoint hpoint
  have ht := (Tower.const hsq a).add (regular_single fun u hu => cast_smooth (hsmooth u hu)) a
  have hinv := ht.inv a (eventually_principal.mpr fun x hx =>
    den_lower_ne hr (hm _ hx.1) x.2) (by
      intro t h
      refine ⟨(((point_cont r).pow 2).add continuous_const).inv₀
        (den_lower_ne hr (hm _ h)) |>.continuousOn,(r^2/2)⁻¹,?_⟩
      filter_upwards [hs.op.mem_nhds h] with u hu θ _
      rw [norm_inv]
      exact inv_anti₀ (by positivity) (den_lower hr (hm _ hu) θ))
  exact (Tower.const (a.const _) a).mul (((Tower.const hpoint a).mul hinv a).mul
    (on_contour hs hr hsr) a) a

end Corner.Variation
