module
public import Resonant.FibreEnergy.Cubic

@[expose] public noncomputable section
namespace Corner.FibreEnergy
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}


lemma line (β : Weight B) (c t : ℝ) (u : X B) :
    cube β c (t • u) = t^3 * cube β c u := by
  simp only [cube,source,β.mass_sq,sq,smul_mul_assoc,mul_smul_comm,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

lemma interchange (u v : X B) : Folds.pair B (u*v) u = Folds.pair B (u*u) v := by
  rw [Folds.pair_mul,Folds.pair_comm]

lemma polar (β : Weight B) (c : ℝ) (u v : X B) :
    c * β.mass v (source β u) =
    ((8:ℝ) * (cube β c ((1/2:ℝ) • (u+v)) - cube β c ((1/2:ℝ) • (u-v))) -
      2 * cube β c v) * (1/6) := by
  rw [line,line,β.comm]
  simp only [cube,source,β.mass_sq,sq,add_mul,mul_add,mul_sub,sub_mul,map_add,map_sub,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,mul_comm v u,interchange u v]
  ring

lemma half_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(1/2:ℝ) • (x+y)‖ ≤ 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [norm_add_le x y]

lemma half_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(1/2:ℝ) • (x-y)‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact half_add hx (by simpa using hy)

def gradient2 (β : Weight B) (c : ℝ) (T : Frame B n) (x : E n) :=
  dual β c T (source β (T x))

lemma projection (β : Weight B) (σ : ι → ℝ) (F : ι → Frame B n)
    (hc : ∀ ξ : ι → E n, (∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) →
      Cost R true (fun i => cube β (σ i) (F i (ξ i))))
    (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) :
    Cost R true (fun i => gradient2 β (σ i) (F i) (ξ i)) := by
  apply vector_cost
  intro j
  have hj : ‖axis j‖ ≤ 1 := by simp [axis]
  have h₁ := hc (fun i => (1/2:ℝ) • (ξ i + axis j)) (hx.mono fun _ h => half_add h hj)
  have h₂ := hc (fun i => (1/2:ℝ) • (ξ i - axis j)) (hx.mono fun _ h => half_sub h hj)
  have h₃ := hc (fun _ => axis j) (Eventually.of_forall fun _ => hj)
  apply ((((h₁.sub h₂).mul_left (Cost.const R 8)).sub
    (h₃.mul_left (Cost.const R 2))).mul (Cost.const R (1/6:ℝ))).congr
  exact Eventually.of_forall fun i => by simp only [gradient2,dual_apply,map_smul,map_add,map_sub]; exact polar ..

end Corner.FibreEnergy
