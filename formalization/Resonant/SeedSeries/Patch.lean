module
public import Resonant.SeedSeries.Transfer

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

structure Setup (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R)
    (O : Set (E N)) : Prop extends Patch O where
  small : O ⊆ RefBuild.region B.B.T
  base : O ⊆ RefBuild.region D.B.T
  cut : ∀ x ∈ O, χ (rho x) = 1

def window (N : ℕ) (a : ℝ) := {x : E N | |rho x| < a}

lemma in_region (H : Built v p U) (ha : a ≤ 1/5) :
    window N a ⊆ RefBuild.region H.B.T := by
  intro x hx
  have hh : |‖x‖-1| < 1/5 := lt_of_lt_of_le hx ha
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith [(abs_lt.mp hh).1])
  have hy : direction x ∈ ((shell N).mean p).surface := by
    rw [zero_set]
    exact direction_mem hn
  have he := (infDist_le_dist_of_mem (x := x) hy).trans_eq (radial_dist hn)
  exact he.trans_lt (hh.trans H.B.T.radius)

lemma setup (hc : Cut χ (1/4)) (B : Built v (seed N k I χ) U)
    (D : Built v (0 : Field N) R) :
    ∃ a > 0, a ≤ 1/5 ∧ Setup B D (window N a) := by
  obtain ⟨b,hb,he⟩ := Metric.eventually_nhds_iff.mp hc.2.2.1
  let a := min b (1/5)
  have ha : 0 < a := lt_min hb (by norm_num)
  have hl : a ≤ 1/5 := min_le_right ..
  have h₁ := in_region B hl
  have h₂ := in_region D hl
  refine ⟨a,ha,hl,⟨⟨?_,fun x hx => (B.B.T.local_info _ (h₁ hx)).1,?_,?_⟩,h₁,h₂,?_⟩⟩
  · exact isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
  · intro g x hx
    change |‖g x‖-1| < a
    rw [g.norm_map]
    exact hx
  · intro x hx
    change |‖x‖-1| < a
    rwa [unit_iff.mp hx,sub_self,abs_zero]
  intro x hx
  apply he
  rw [dist_zero_right,Real.norm_eq_abs]
  exact lt_of_lt_of_le hx (min_le_left ..)

lemma w_reg (H : Built v p U) (hs : O ⊆ RefBuild.region H.B.T) (j : ℕ) : Reg O (H.W j) :=
  (H.inner.bound j).reg.restrict hs

lemma w_admits (H : Built v p U) (hs : O ⊆ RefBuild.region H.B.T) (j : ℕ)
    (x : E N) (hx : x ∈ O) : Admissible (H.W j x) := admits (H.inner.bound j) (hs hx)

lemma w_zero (H : Built v p U) (hd : Geometry ((shell N).mean p))
    (hs : O ⊆ RefBuild.region H.B.T) :
    EqOn (H.W 0) (fun _ => v.lower) O := fun _ hx => lead hd H.inner (hs hx)

lemma w_step (H : Built v p U) (hd : Geometry ((shell N).mean p))
    (hs : O ⊆ RefBuild.region H.B.T) (ho : Patch O) (j : ℕ) :
    EqOn (applyA v (H.W (j+1))) (RefBuild.source rho (Lap p) H.W j) O := by
  have he := mixed_agree (Y := H.W j) (Z := H.W j) ho.isOpen
    (fun _ hx => RefBuild.coord_smooth H.B.T _ (hs hx)) ho.signed
    (fun _ hx => on_radius (hs hx)) (fun _ _ => rfl)
  intro x hx
  rw [applyA,ShellInvariant.step hd H.inner (hs hx)]
  simp only [RefBuild.source,Pi.sub_apply,Pi.add_apply,he hx]

end Corner.SeedSeries
