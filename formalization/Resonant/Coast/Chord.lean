module
public import Resonant.Coast.Collared

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

variable {A : Set (E N)}

lemma foot_diff (M : Patch d e Φ Ψ) (hd : Geometry d) (H : Region d A r)
    {z : E N} (hz : z ∈ A) : ContDiffAt ℝ ∞ (Φ ∘ foot d) z :=
  ((M.forward _ (frontier_subset_closure (foot_info hd z).1)).1).comp z (H.smooth z hz)

lemma project_lower (M : Patch d e Φ Ψ) (hd : Geometry d) (H : Region d A r)
    (hc : ∀ z ∈ A, ‖fderiv ℝ (Φ ∘ foot d - foot d) z‖ ≤ 1/2)
    (hx : x ∈ frontier d.Ω) (hy : y ∈ frontier d.Ω) (h : dist x y ≤ r) :
    dist x y ≤ 2*dist (Φ x) (Φ y) := by
  have hs := H.near _ hy
  have he := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := Φ ∘ foot d - foot d)
    (fun _ hz => ((foot_diff M hd H (hs hz)).sub (H.smooth _ (hs hz))).differentiableAt (by simp))
    (fun z hz => hc _ (hs hz)) (mem_closedBall_self H.pos.le) (mem_closedBall.mpr h)
  simp only [Pi.sub_apply,Function.comp_apply,foot_same hd hx,foot_same hd hy] at he
  rw [dist_eq_norm,dist_eq_norm]
  have hh : Φ x - x - (Φ y - y) = Φ x - Φ y - (x-y) := by abel
  rw [hh,norm_sub_rev (Φ x - Φ y)] at he
  linarith [norm_sub_norm_le (x-y) (Φ x - Φ y)]

lemma remainder (h : dist x y ≤ r)
    (hs : ∀ z ∈ closedBall x r, ContDiffAt ℝ ∞ Φ z)
    (hb : ∀ z ∈ closedBall x r, ‖iteratedFDeriv ℝ 2 Φ z‖ ≤ C) :
    ‖Φ y - Φ x - fderiv ℝ Φ x (y - x)‖ ≤ C * dist x y ^ 2 := by
  have ht := convex_closedBall x (dist y x)
  have hc := closedBall_subset_closedBall (x := x) ((dist_comm y x).trans_le h)
  have h₀ := mem_closedBall_self (x := x) (dist_nonneg (x := y) (y := x))
  have hC := (norm_nonneg _).trans (hb x (hc h₀))
  rw [dist_comm,sq,dist_eq_norm,← mul_assoc]
  refine ht.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := Φ)
    (fun _ hz => (hs _ (hc hz)).differentiableAt (by simp)) ?_ h₀ (mem_closedBall.mpr le_rfl)
  intro z hz
  have hz' : ‖z-x‖ ≤ ‖y-x‖ := by simpa only [mem_closedBall,dist_eq_norm] using hz
  refine le_trans (ht.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ Φ)
    (fun _ hw => ((hs _ (hc hw)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (C := C) ?_ h₀ hz) (mul_le_mul_of_nonneg_left hz' hC)
  intro w hw
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact hb w (hc hw)

lemma normal_zero (he : Geometry e) (hy : ∀ z, Φ z ∈ frontier e.Ω)
    (hs : DifferentiableAt ℝ Φ x) (hn : Outward e.Ω (Φ x) n) (v : E N) :
    ⟪n,fderiv ℝ Φ x v⟫ = 0 := by
  obtain ⟨q,hq,_,_,ho,rfl⟩ := hn
  have hi := (hq.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hz : q ∘ Φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hs.continuousAt.eventually hi,hs.continuousAt.eventually ho.eventually_nhds]
      with z hz hz'
    exact boundary_zero (x := Φ z) (f := q) he (hy z) hz.continuousAt hz'
  have hh := fderiv_comp x (hq.differentiableAt (by simp)) hs
  rw [hz.fderiv_eq,fderiv_fun_const] at hh
  rw [real_inner_smul_left,inner_gradient_left,← ContinuousLinearMap.comp_apply,← hh,
    Pi.zero_apply,zero_apply,mul_zero]

end Corner.Coast
