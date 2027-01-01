module
public import Resonant.Carrier.Pairing

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


structure Three (M : Cylinder) (b A : ℝ) (a d : ℝ → ℂ) : Prop where
  base : Tone 0 A a
  side : Tone b A d
  center : ∀ x, ‖a x‖^2 = 4*(Nzero M x)^2
  square : ∀ x, ‖d x‖^2 = (Nzero M x)^2

lemma main_pair (hU : Response v 0 p U) (hV : Response v 4 q V) (H : Three M b A a₀ a₁)
    (hc : c = -avg (fun x => Nzero M x ^ 2) * (4*p+2*q)) :
    let F := forcingLine v
    (c:ℂ) +
      (bracket (tensor F a₀) (tensor U a₀) + bracket (tensor F a₁) (tensor V a₁) +
        bracket (tensor F (star a₁)) (tensor V (star a₁))) = 0 := by
  have hz : ∀ x, ‖(star a₁) x‖^2 = (Nzero M x)^2 :=
    fun x => by rw [Pi.star_apply,norm_star,H.square]
  dsimp only
  rw [hU.diag H.center,hV.diag H.square,hV.diag hz,hc]
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  push_cast
  ring

lemma six {A B : ℝ} {x y z u v w : ℂ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hz : ‖z‖ ≤ B)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ A) :
    ‖x+y+(z+u)+(v+w)‖ ≤ 4*A + 2*B := by
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add hx hy))
      ((norm_add_le ..).trans (add_le_add hz hu))))
    ((norm_add_le ..).trans (add_le_add hv hw))).trans_eq (by ring))

lemma spacing (hb : 1 ≤ ε*|b|) :
    1 ≤ ε*|b-0| ∧ 1 ≤ ε*|-b-0| ∧ 1 ≤ ε*|0-b| ∧ 1 ≤ ε*|0- -b| ∧
    1 ≤ ε*|-b-b| ∧ 1 ≤ ε*|b- -b| := by
  simp only [sub_zero,abs_neg,zero_sub,zero_add,sub_neg_eq_add,← neg_add']
  have he : 1 ≤ ε*|b+b| := by rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  exact ⟨hb,hb,hb,hb,he,he⟩

theorem three_pair (hv : Calibrated v) (hU : Response v 0 p U) (hV : Response v 4 q V)
    (H : Three M b A a₀ a₁) (hc : c = -avg (fun x => Nzero M x ^ 2) * (4*p+2*q))
    (hε : 0 ≤ ε) (hb : 1 ≤ ε*|b|) :
    ‖(c:ℂ) + bracket (rhs v a₀ a₁) (total U V a₀ a₁)‖ ≤
      (4*|q|+2*|p|)*(4*A*A)*ε := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := spacing hb
  rw [rhs,terms (source_rapid hv) hU.radial hV.radial H.base.circ H.side.circ,
    ← add_assoc,main_pair hU hV H hc,zero_add]
  exact (six (hV.off H.base H.side hε h₁) (hV.off H.base H.side.star hε h₂)
    (hU.off H.side H.base hε h₃) (hU.off H.side.star H.base hε h₄)
    (hV.off H.side H.side.star hε h₅) (hV.off H.side.star H.side hε h₆)).trans_eq (by ring)


end Corner.Carrier
