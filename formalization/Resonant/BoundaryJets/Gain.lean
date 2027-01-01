module
public import Resonant.BoundaryJets.Recover

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

def Insulated (B : ℕ → Data N) (Y : ℕ → Field N) := ∀ i, Neumann (B i) (Y i)

lemma classical (h : Reg B Y) (hn : Insulated B Y) (i : ℕ) : ClassicalField (B i) (Y i) :=
  ⟨fun x hx => (h i x hx).of_le (by simp),hn i⟩

lemma gradient_small (M : Motion atTop B d P Q) (hn : Insulated B Y)
    (h : Jet B true Y 0) (hl : Jet B false (delta Y) 0) : Jet B true Y 1 := by
  obtain ⟨C,hC,p,hp⟩ := Coast.weight M
  obtain ⟨K,hK,hb⟩ := (show ∃ K > (0:ℝ), _ from hl.value)
  refine Jet.of_norm h.reg fun j hj => ?_
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact h.norm
  intro ε hε
  let ρ := min 1 (min ((1/10)/C) ((ε/K)/24))
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ ≤ 1 := min_le_left ..
  have ht : C*ρ ≤ 1/10 := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact (min_le_right ..).trans (min_le_left ..)
  have he : K*(24*ρ) ≤ ε := by
    rw [mul_comm,← le_div_iff₀ hK,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<24)]
    exact (min_le_right ..).trans (min_le_right ..)
  filter_upwards [hp,hb,h.value (K*ρ^2) (by positivity)] with i hi hj hu x hx
  rw [magnitude,abs_norm,norm_iteratedFDeriv_one]
  exact (Reflecting.gradient_scale hi (classical h.reg hn i) hr hr' ht hK hu hj x hx).trans he

lemma improves (M : Motion atTop B d P Q) (hn : Insulated B Y)
    (h : Jet B true Y k) (hb : Jet B false Y (k+1)) (hl : Jet B false (delta Y) k)
    (ht : ∀ l < k, Jet B true (delta Y) l) : Jet B true Y (k+1) := by
  induction k generalizing Y with
  | zero => exact gradient_small M hn h hl
  | succ k ih =>
    refine recover M h hb (ht _ (by omega)) ?_
    intro F Φ H
    refine ih (fun i => (H.good i).acts _ (classical h.reg hn i)) (h.action H)
      (hb.action H) (hb.lap_action hl H) ?_
    intro l hlt
    exact (h.mono (l := l+2) (by omega)).lap_action (ht (l+1) (by omega)) H

end Corner.BoundaryJets
