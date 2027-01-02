module
public import Resonant.Band.Log

@[expose] public noncomputable section
namespace Corner.Band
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
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


lemma b_eq (M : Cylinder) (q : Point) : bval M (loc q) = valB M q.h q.p := by
  simp only [bval,loc,physical,Function.comp_apply,Function.uncurry_apply_pair,valB,radius,
    mul_right_comm q.h q.p.1]

lemma c_eq (M : Cylinder) (q : Point) : cval M (loc q) = valC M q.h q.p := by
  simp only [cval,loc,physical,Function.comp_apply,Function.uncurry_apply_pair,valC,radius,
    mul_right_comm q.h q.p.1]

lemma u_eq (M : Cylinder) (q : Point) : uval M (loc q) = valU M q.h q.p := by
  simp only [uval,loc,physical,Function.comp_apply,Function.uncurry_apply_pair,valU,radius,
    mul_right_comm q.h q.p.1]

lemma src_zero (M : Cylinder) (x : ℝ) : src M (0,x) = Nzero M x := by
  simp [src,bval,uval,physical,Frame.zero_b,Nzero]

lemma zz_diff (H : Strip.Frame M) : (fun q => zz M (loc q) - 1) =O[limit] E := by
  refine (zz_smooth H).change.congr_left fun q => ?_
  simp [zz,bval,physical,Frame.zero_b,(H.pos q.p.2).ne']

lemma xx_diff (H : Strip.Frame M) : (fun q => xx M (loc q) - M.ρ^2) =O[limit] E := by
  refine (xx_smooth H).change.congr_left fun q => ?_
  simp [xx,bval,cval,physical,Frame.zero_b,H.zero_c,(H.pos q.p.2).ne']

lemma cutoff (H : Strip.Frame M) : (fun q => switch M q.h q.p.1) =O[limit] fun _ => (1:ℝ) := by
  apply isBigO_of_le
  intro q
  obtain ⟨ha,hb⟩ := H.range (q.p.1/Rlog q.h)
  rw [switch,Real.norm_eq_abs,abs_of_nonneg ha,norm_one]
  exact hb

lemma mult_diff (H : Strip.Frame M) :
    (fun q => multiplier M q.h q.p.1 q.p.2 - Nzero M q.p.2) =O[limit] T := by
  refine (((cutoff H).mul (src_smooth H).change).congr ?_ (g₂ := E) (fun q => one_mul _)).trans et
  intro q
  rw [src_zero,src,b_eq,u_eq,multiplier,valB,valU,radius]
  ring

theorem mult_uniform (hm : ModelSmooth M) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x, |multiplier M h z x - Nzero M x| ≤ C*rate h := by
  obtain ⟨C,hC,he⟩ := (mult_diff (frame hm)).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [valid hm,freq.mp he.bound] with h hd hr z x
  have hh := rate_pos hd.hp
  by_cases hz : |z| ≤ 2*Rlog h
  · have ht := hr (z,x) hz
    change ‖multiplier M h z x - Nzero M x‖ ≤ C*‖rate h‖ at ht
    rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh] at ht
  · simp [multiplier,hd.off (le_of_not_ge hz),mul_pos hC hh |>.le]


end Corner.Band
