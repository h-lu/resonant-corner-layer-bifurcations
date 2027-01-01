module
public import Resonant.Coast.Ray
public import Resonant.Roam.Recovery

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

variable {A : Set (E N)}

lemma near_inner (M : Patch d e Φ Ψ) (hd : Geometry d) (he : Geometry e) (H : Region d A r)
    (hC : 0 ≤ C) (hb : ∀ z ∈ A, ‖iteratedFDeriv ℝ 2 (Φ ∘ foot d) z‖ ≤ C)
    (hc : ∀ z ∈ A, ‖fderiv ℝ (Φ ∘ foot d - foot d) z‖ ≤ 1/2)
    (hx : x ∈ frontier d.Ω) (hy : y ∈ frontier d.Ω) (h : dist x y ≤ r)
    (hn : Outward e.Ω (Φ x) n) :
    |⟪n,Φ y-Φ x⟫| ≤ 4*C*dist (Φ x) (Φ y)^2 := by
  have hh := remainder h (fun _ hz => foot_diff M hd H (H.near _ hx hz))
    (fun _ hz => hb _ (H.near _ hx hz))
  have ha := normal_zero (Φ := Φ ∘ foot d) (x := x) he
    (fun z => edge_map (x := foot d z) (Φ := Φ) M hd he (foot_info hd z).1)
    ((foot_diff M hd H (H.near _ hx (mem_closedBall_self H.pos.le))).differentiableAt (by simp))
    (n := n) (by simpa [Function.comp_apply,foot_same hd hx] using hn) (y-x)
  have h₀ : ‖n‖ = 1 := by
    simpa [inward_eq he (edge_map M hd he hx) hn] using inward_norm he (edge_map M hd he hx)
  have ht := (abs_real_inner_le_norm n _).trans
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [h₀,one_mul,inner_sub_right,ha,sub_zero] at ht
  simp only [Function.comp_apply,foot_same hd hx,foot_same hd hy] at ht
  refine ht.trans ?_
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (project_lower M hd H hc hx hy h) 2) hC
  linarith

lemma far_inner (he : Geometry e) (hx : x ∈ frontier e.Ω)
    (hr : 0 < r) (h : r/2 ≤ dist x y) (hn : Outward e.Ω x n) :
    |⟪n,y-x⟫| ≤ 2/r*dist x y^2 := by
  have h₀ : ‖n‖ = 1 := by
    simpa [inward_eq he hx hn] using inward_norm he hx
  refine (abs_real_inner_le_norm n _).trans ?_
  rw [h₀,one_mul,← dist_eq_norm,dist_comm,div_mul_eq_mul_div,le_div_iff₀ hr]
  nlinarith [dist_nonneg (x := x) (y := y)]

lemma along (M : Motion atTop B d P Q) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ x ∈ frontier (B i).Ω, ∀ n, Outward (B i).Ω x n →
      ∀ y ∈ frontier (B i).Ω, |⟪n,y-x⟫| ≤ C * dist x y^2 := by
  obtain ⟨A,r,H⟩ := region M.limit
  obtain ⟨C,hC,hb⟩ := hess_bound M H
  have hr := H.pos
  refine ⟨max (4*C) (2/r),by positivity,?_⟩
  filter_upwards [hb,closeness M H,M.converge 0 (r/4) (by positivity)]
    with i hi hc hm x hx n hn y hy
  let X := Q i x
  let Y := Q i y
  have hX := edge_map (M.coord i).symm (M.valid i) M.limit hx
  have hY := edge_map (M.coord i).symm (M.valid i) M.limit hy
  have he := ((M.coord i).backward x (frontier_subset_closure hx)).2.2
  have he' := ((M.coord i).backward y (frontier_subset_closure hy)).2.2
  rcases le_total (dist X Y) r with h|h
  · have h₁ := near_inner (M.coord i) M.limit (M.valid i) H hC.le hi hc hX hY h
      (n := n) (by rwa [he])
    rw [he,he'] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  have h₁ := hm.1 0 le_rfl _ (frontier_subset_closure hX)
  have h₂ := hm.1 0 le_rfl _ (frontier_subset_closure hY)
  simp only [norm_iteratedFDeriv_zero,Pi.sub_apply,id_eq,he,he',← dist_eq_norm] at h₁ h₂
  have hs : r/2 ≤ dist x y := by
    change r ≤ dist (Q i x) (Q i y) at h
    linarith [dist_triangle (Q i x) x (Q i y),dist_triangle x y (Q i y),dist_comm x (Q i x)]
  exact (far_inner (M.valid i) hx hr hs hn).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

end Corner.Shore
