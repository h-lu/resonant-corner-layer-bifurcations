module
public import Resonant.Smooth.Recover

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma flat_bounds {U : Field N} {T : E N → Form N} (p : SmoothPatch e r T U)
    (hV : ∀ x ∈ closedBall 0 r, Half x V) :
    Elliptic.Bounds (B N r) (field e T) (V ∘ fold e) ∧
      LocHalf (B N r) (V ∘ fold e) := by
  have hc : ContinuousOn V (closedBall 0 r) :=
    fun x hx => (hV x hx).continuous.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  have hh (x) (hx : x ∈ ball (0:E N) r) : Half x (V ∘ fold e) :=
    (hV _ (ball_subset_closedBall (fold_ball e hx))).comp_lip (isOpen_ball.mem_nhds hx)
      (fold_lip p.unit r)
  have hc' : ContinuousOn (V ∘ fold e) (ball 0 r) :=
    fun x hx => (hh x hx).continuous.continuousWithinAt
  exact ⟨⟨p.bounds.elliptic,p.bounds.meas,hc'.aestronglyMeasurable isOpen_ball.measurableSet,
    ⟨C,fun _ hx => hC _ (ball_subset_closedBall (fold_ball e hx))⟩,p.bounds.lip⟩,hh⟩

lemma reflect_half {U : Field N} {T : E N → Form N} {z : W (upper e r)}
    (hN : 0 < N) (p : SmoothPatch e r T U)
    (hV : ∀ x ∈ closedBall 0 r, Half x V)
    (hu : HalfEquation T V z) (hs : s < r)
    (ha : ⇑(W1p.value z) =ᵐ[volume.restrict (upper e r : Set (E N))] f)
    (hc : ContinuousOn f (upper e r : Set (E N))) :
    ∃ w : W (B N s), Twice w ∧ LocHalf (B N s) (preciseGrad w) ∧
      TangentC1 e s (precise w) ∧ (∀ x ∈ ball 0 s, TangentH e x (precise w)) ∧
      IsEvenOn e s (precise w) ∧ EqOn (precise w) f (upper e s : Set (E N)) := by
  obtain ⟨u,hu'⟩ := even_ext p.unit z
  obtain ⟨h,h₁⟩ := flat_bounds p hV
  have he := Nonlinear.reflected_eq p.unit h hu hu'
  have hb := ball_le (N := N) hs.le
  let w := W1p.restrictL hb u
  have hw : Twice w := twice (B := B N s) h he isBounded_ball.isCompact_closure (smaller hs)
  have hw' := he.mono hb
  have q := p.on_smaller hs.le
  have hg : LocHalf (B N s) (preciseGrad w) := by
    cases N with
    | zero => exact (lt_irrefl _ hN).elim
    | succ n => exact holder_grad (h.mono hb) hw'
  have ha' : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 s)] evenVal e (W1p.value z) :=
    (W1p.value_restrictL_ae hb u).trans
      (hu'.val.filter_mono (ae_mono (Measure.restrict_mono (ball_subset_ball hs.le) le_rfl)))
  refine ⟨w,hw,hg,?_,?_,even_precise p.unit (precise_smooth hg).1.continuousOn ha',
    upper_precise hs.le ha' ha hc⟩
  · intro v hv
    obtain ⟨D',hD⟩ := q.direction hv
    exact (tangent_c1 hN (h.mono hb) q.symmetric (fun x hx => h₁ x (hb hx)) hw hw' hD).congr
      (fun x _ => D_grad _ _ _)
  · intro x hx v hv b
    obtain ⟨D',hD⟩ := q.direction hv
    exact tangent_half hN (h.mono hb) q.symmetric (fun y hy => h₁ y (hb hy)) hw hw' hD b x hx

lemma boundary_half {z : W O} (hN : 0 < N) (hv : Outward O a v)
    (hV : Half a V)
    (hu : ∀ w : W O, energyFormH1 (fun _ => 1) 0 V z w = 0)
    (hc : ContDiffOn ℝ 2 (precise z) (O : Set (E N)))
    (hp : ∀ x ∈ O, Lap (precise z) x = V x * precise z x) :
    ∃ g : Field N, C2H a g ∧
      (∀ᶠ y in 𝓝 a, y ∈ O → g y = precise z y) ∧ fderiv ℝ g a v = 0 := by
  obtain ⟨r,hr,F,Φ,h0,hF,c,p,_⟩ := local_chart (V := fun _ => 0) hv contDiffAt_const
  have hv' : Half 0 (V ∘ Φ) :=
    (show Half (Φ 0) V by rwa [h0]).comp
      ((c.reverse 0 (mem_closedBall_self hr.le)).of_le (by decide))
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds (0:E N) hr) hv'.eventually)
  have hsr : s ≤ r := by
    have h : ‖v‖ = 1 := by simpa using c.unit
    have h' := (hs' (show s • v ∈ closedBall 0 s by simp [norm_smul,h,abs_of_pos hs])).1
    exact le_of_lt (by simpa [norm_smul,h,abs_of_pos hs] using h')
  have cq := c.mono hsr
  have hh (x) (hx : x ∈ closedBall (0:E N) s) : Half x (mass Φ V) :=
    (Half.of_c1 ((jac_smooth (cq.reverse _ hx)
      (lt_of_lt_of_le (by norm_num) (cq.det _ hx))).of_le (by decide))).mul (hs' hx).2
  obtain ⟨u,hu',ha⟩ := cq.half_transfer hu
  obtain ⟨w,hw,hg,ht,hk,hf,he⟩ := reflect_half hN (p.on_smaller hsr) hh hu' (half_lt_self hs) ha
    (hc.continuousOn.comp (cq.Φ_cont.mono inter_subset_left) cq.maps)
  have c' := cq.mono (half_le_self hs.le)
  have hb : (0 : E N) ∈ ball 0 (s/2) := mem_ball_self (half_pos hs)
  have hz' : F a = 0 := h0 ▸ (c'.inv hb)
  have hh := reflected_c2h c' O.isOpen (V := V)
    (fun _ hx => (hs' (closedBall_subset_closedBall (half_le_self hs.le)
      (ball_subset_closedBall hx))).2) hc hp hw hg ht hk hf he hb
  have hh' : C2H (F a) (precise w) := by rwa [hz']
  have hd : ContDiffAt ℝ 3 F a := h0 ▸ c'.forward 0 (ball_subset_closedBall hb)
  refine ⟨precise w ∘ F,hh'.comp hd,?_,?_⟩
  · have hm : a ∈ Φ '' ball 0 (s/2) := ⟨0,hb,h0⟩
    filter_upwards [c'.open_image.mem_nhds hm] with y hy h
    obtain ⟨x,hx,rfl⟩ := hy
    rw [Function.comp_apply,c'.inv hx,he (show x ∈ upper (-v) (s/2) from ⟨hx,(c'.inside x hx).mp h⟩)]
    rfl
  · have hn := hf.normal c'.unit (hh.smooth.of_le (by decide)) hb (map_zero _)
    rw [D,map_neg,neg_eq_zero] at hn
    rw [((hh'.smooth.differentiableAt (by decide)).hasFDerivAt.comp a hF).fderiv,hz']
    exact hn

end Corner.Up

