module
public import Resonant.Smooth.Gradient

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}


lemma Grad.half (h : Grad z p) : Bar P.d 0 (extn z) := by
  intro a ha
  by_cases hO : a ∈ P.d.Ω
  · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (P.ok.isOpen.mem_nhds hO)
    exact AtB.of_half (Half.of_lip (ball_mem_nhds a hr)
      ((convex_ball a r).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun _ hy => (h _ (hs hy)).1) (C := ‖forms p‖₊) (fun _ hy => h.bound (hs hy))))
  have hb : a ∈ frontier P.d.Ω := P.ok.isOpen.frontier_eq.symm ▸ ⟨ha,hO⟩
  obtain ⟨v,hv⟩ := P.ok.domain.2.2.2 a hb
  obtain ⟨r,hr,F,Φ,h₀,_,c,_⟩ := local_chart (V := fun _ => 0) hv contDiffAt_const
  have hd : ContinuousOn (fderiv ℝ Φ) (closedBall 0 r) :=
    fun y hy => ((c.reverse _ hy).continuousAt_fderiv (by decide)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hd
  have hc : Convex ℝ (upper (-v) r : Set (E N)) :=
    (convex_ball 0 r).inter (convex_halfSpace_gt (height (-v)).isLinear 0)
  have hl : LipschitzOnWith (‖forms p‖₊ * C.toNNReal) (extn z ∘ Φ)
      (upper (-v) r : Set (E N)) := by
    refine hc.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (h _ (c.maps hy)).1.comp y (c.Φ_diff hy.1)) ?_
    intro y hy
    rw [fderiv_comp _ (h _ (c.maps hy)).1 (c.Φ_diff hy.1)]
    exact (ContinuousLinearMap.opNNNorm_comp_le ..).trans
      (mul_le_mul' (show ‖fderiv ℝ (extn z) (Φ y)‖₊ ≤ ‖forms p‖₊ from h.bound (c.maps hy))
        (show ‖fderiv ℝ Φ y‖₊ ≤ C.toNNReal from
          (hC y (ball_subset_closedBall hy.1)).trans (Real.le_coe_toNNReal _)))
  obtain ⟨g,hg,he⟩ := hl.extend_real
  have h0 : (0:E N) ∈ ball 0 r := mem_ball_self hr
  have hF : ContDiffAt ℝ 1 F a := h₀ ▸ (c.forward 0 (ball_subset_closedBall h0)).of_le (by decide)
  refine ⟨g ∘ F,(Half.of_lip univ_mem hg.lipschitzOnWith).comp hF,?_⟩
  filter_upwards [c.open_image.mem_nhds (show a ∈ Φ '' ball 0 r from ⟨_,h0,h₀⟩)] with y hy h
  obtain ⟨y,hy,rfl⟩ := hy
  rw [Function.comp_apply,c.inv hy]
  exact (he (show y ∈ upper (-v) r from ⟨hy,(c.inside _ hy).mp h⟩)).symm

def Regular (P : Base N) : ℕ → X P → Prop
  | 0, _ => True
  | k+1, z => ∃ p, Grad z p ∧ ∀ i, Regular P k (p i)

lemma Regular.bar (h : Regular P (n+1) z) : Bar P.d n (extn z) := by
  induction n generalizing z with
  | zero => obtain ⟨p,hp,_⟩ := h; exact hp.half
  | succ n ih =>
    obtain ⟨p,hp,hq⟩ := h
    have hj (i) := (ih (hq i)).congr (g := D (extn z) (standard i)) P.ok (fun _ hx => (hp _ hx).2 i)
    have hrec (k : ℕ) (hk : k ≤ n+1) : Bar P.d k (extn z) := by
      induction k with
      | zero => exact hp.half
      | succ k ih' =>
        intro x hx
        rw [AtB]
        exact ⟨ih' (by omega) _ hx,Eventually.of_forall fun _ hy => (hp _ hy).1,
          fun i => (hj i).mono (by omega) x hx⟩
    exact hrec _ le_rfl

lemma Regular.of_bar (h : Bar P.d n (extn z)) : Regular P n z := by
  induction n generalizing z with
  | zero => trivial
  | succ n ih =>
    choose f hf he using fun i => (h.coord i).extension P.ok
    let p := fun i => res P (f := f i) (fun y _ => (hf i y).continuous.continuousWithinAt)
    have hp (i) (y) (hy : y ∈ P.d.Ω) : extn (p i) y = D (extn z) (standard i) y := by
      rw [extn_eq _ (subset_closure hy)]
      exact he i hy
    exact ⟨p,fun x hx => ⟨h.diff hx,fun i => (hp i x hx).symm⟩,
      fun i => ih ((h.coord i).congr P.ok (fun _ hy => hp i _ hy))⟩

end Corner.Up

