module
public import Resonant.Physical.Boundary

/-! At the first bootstrap step the coefficient multiplying the
unknown is only bounded and measurable, also on the reflected ball. -/
public noncomputable section
namespace Corner.Nonlinear
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {N : ℕ} {d : Data N} {hd : Geometry d} {u : Space hd}
  {Ω : Set (E N)} {a v e : E N} {r : ℝ} {V : Field N}

lemma first {O : Opens (E N)} {A : Elliptic.Coeff N} {z : W O}
    (hN : 0 < N) (h : Elliptic.Bounds O A V) (hz : Equation A V z) :
    ContDiffOn ℝ 1 (precise z) (O : Set (E N)) := by
  cases N with
  | zero => exact (lt_irrefl _ hN).elim
  | succ n => exact (precise_smooth (holder_grad h hz)).1

lemma reflected_eq {T : E N → Form N} {z : W (upper e r)} {w : W (B N r)}
    (he : ‖e‖ = 1) (hb : Elliptic.Bounds (B N r) (field e T) (V ∘ fold e))
    (hu : HalfEquation T V z) (hw : IsEvenExt z w) :
    Equation (field e T) (V ∘ fold e) w := by
  refine equation_of_test hb w ?_
  intro φ
  obtain ⟨hi,ht⟩ := term_test hb w hw.val hw.grad φ
  rw [op_field] at hi ht
  refine (ht.trans (split_int he hi)).trans ?_
  have hφ := φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hc := φ.hasCompactSupport
  have hc' : HasCompactSupport ((φ : Field N) ∘ R e) := hc.comp_homeomorph (R e).toHomeomorph
  refine Eq.trans ?_ (hu ((φ : Field N) + (φ : Field N) ∘ R e)
    (hφ.add (hφ.comp (R e).contDiff)) (hc.add hc') ((tsupport_add _ _).trans
      (union_subset φ.tsupport_subset (supp_R e φ.tsupport_subset))))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (upper e r).isOpen.measurableSet] with x hx
  exact term_pair he _ _ _ _ hφ (x := x) hx.2

lemma chart_bounds {F Φ : E N → E N} {U : Field N}
    (c : Flatten.Chart Ω e r F Φ) (p : SmoothPatch e r (tensor F Φ) U)
    (hm : Measurable V) (h : ∃ C, ∀ x, ‖V x‖ ≤ C) :
    Elliptic.Bounds (B N r) (field e (tensor F Φ)) (mass Φ V ∘ fold e) := by
  have hj : ContinuousOn (Flatten.jac Φ) (closedBall 0 r) := fun x hx =>
    (jac_smooth (c.reverse _ hx) (lt_of_lt_of_le (by norm_num) (c.det _ hx)))
      |>.continuousAt.continuousWithinAt
  have hf := (fold_lip c.unit r).continuousOn
  have ht : MapsTo (fold e) (ball 0 r) (ball 0 r) := fun _ hx => fold_ball e hx
  refine ⟨p.bounds.elliptic,p.bounds.meas,?_,?_,p.bounds.lip⟩
  · have h₁ := ((hj.mono ball_subset_closedBall).comp hf ht).aemeasurable (μ := volume) isOpen_ball.measurableSet
    have h₂ := (c.Φ_cont.comp hf ht).aemeasurable (μ := volume) isOpen_ball.measurableSet
    exact (h₁.mul (hm.comp_aemeasurable h₂)).aestronglyMeasurable
  · obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hj
    obtain ⟨D,hD⟩ := h
    refine ⟨C*D,fun x hx => ?_⟩
    rw [Function.comp_apply,mass,norm_mul]
    have hi := hC _ (ball_subset_closedBall (ht hx))
    exact mul_le_mul hi (hD _) (norm_nonneg _) ((norm_nonneg _).trans hi)

lemma extension {O : Opens (E N)} {z : W O} (hN : 0 < N) (hv : Outward O a v)
    (hm : Measurable V) (h : ∃ C, ∀ x, ‖V x‖ ≤ C)
    (hu : ∀ w : W O, energyFormH1 (fun _ => 1) 0 V z w = 0)
    (hc : ContinuousOn (precise z) (O : Set (E N))) :
    ∃ g : Field N, ContDiffAt ℝ 1 g a ∧ ∀ᶠ y in 𝓝 a, y ∈ O → g y = precise z y := by
  obtain ⟨r,hr,F,Φ,h0,hF,c,p,_⟩ := local_chart (V := fun _ => 0) hv contDiffAt_const
  obtain ⟨y,hy,ha⟩ := c.half_transfer hu
  obtain ⟨w,hw⟩ := even_ext c.unit y
  have hb := chart_bounds c p hm h
  have hg := first hN hb (reflected_eq c.unit hb hy hw)
  have he := upper_precise le_rfl hw.val ha (hc.comp (c.Φ_cont.mono inter_subset_left) c.maps)
  have hzero : (0 : E N) ∈ ball 0 r := mem_ball_self hr
  have hz : F a = 0 := h0 ▸ c.inv hzero
  have hp : ContDiffAt ℝ 1 (precise w) (F a) := by
    rw [hz]; exact hg.contDiffAt (isOpen_ball.mem_nhds hzero)
  have hd : ContDiffAt ℝ 1 F a :=
    h0 ▸ (c.forward 0 (ball_subset_closedBall hzero)).of_le (by decide)
  refine ⟨precise w ∘ F,hp.comp a hd,?_⟩
  have hn : a ∈ Φ '' ball 0 r := ⟨0,hzero,h0⟩
  filter_upwards [c.open_image.mem_nhds hn] with x hx hh
  obtain ⟨x,hx,rfl⟩ := hx
  rw [Function.comp_apply,c.inv hx,he (show x ∈ upper (-v) r from ⟨hx,(c.inside x hx).mp hh⟩)]
  rfl

end Corner.Nonlinear
