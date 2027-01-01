module
public import Resonant.Cluster.Reference
public import Resonant.Cluster.Transport
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
def change (β : Weight B) (U : Family N) (h t : ℝ) :=
  h^2 • (β.square * (potential B U (timeH h t) - potential B U h))

lemma shift_time (β : Weight B) (ha : At B U h) (hb : At B U (timeH h t)) :
    Transport β h (ref B U h) (timeH h t) (ref B U (timeH h t))
      (change β U h t) (ratio h (timeH h t)) := by
  have he := transport β ha.pos hb.pos (ref B U h) (ref B U (timeH h t))
  rw [perturb,pot_eq ha,pot_eq hb] at he
  exact he

lemma ratio_limit (ht : Tendsto τ R.l (𝓝 0)) :
    Tendsto (fun i => ratio (R.h i) (timeH (R.h i) (τ i))) R.l (𝓝 1) := by
  have he : Tendsto (fun i => Real.exp (τ i) ^ 2) R.l (𝓝 1) := by
    simpa only [Real.exp_zero,one_pow] using (ht.rexp.pow 2)
  apply he.congr'
  filter_upwards [R.pos] with i hi
  rw [ratio,timeH,mul_pow,mul_comm (R.h i ^ 2),mul_assoc,mul_inv_cancel₀
    (sq_pos_of_pos hi).ne',mul_one]

lemma ratio_path (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ) :
    Path R τ false n (fun i t => ratio (R.h i) (timeH (R.h i) t)) :=
  ((Run.clock ht n).pow 2).mul (Run.fixed (inv_sq R))

lemma Setting.change_path (E : Setting β U c) (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ) :
    Path R τ false n (fun i t => change β U (R.h i) t) := by
  have hd := (E.pot_path ht n 0).base.sub (Run.fixed (E.potential_cost R))
  exact (hd.mul_left (Run.const R τ n β.square)).smul (Run.fixed (Cost.pow R 2))

lemma Setting.change_flat (E : Setting β U c) (ht : Cost R true τ) :
    Cost R true (fun i => change β U (R.h i) (τ i)) := by
  have hd : Cost R true (fun i => timePot B U R i (τ i) - timePot B U R i 0) :=
    flat_drift ht (fun _ hs => (E.pot_path (flat_zero hs) 0 0).base.reg)
      (fun _ hs => (E.pot_path (flat_zero hs) 1 0).base.deriv.val)
  simp only [timePot,timeH,Real.exp_zero,mul_one] at hd
  exact (hd.mul_left (Cost.const R β.square)).smul (Cost.pow R 2)

lemma to_window {Y : Type} [NormedAddCommGroup Y] {w : ι × ℝ → Y}
    (hw : Cost (narrow R) true w) :
    ∀ᶠ p in atTop, Tendsto w (boxes R p).l (𝓝 0) := by
  filter_upwards [narrow_iff.mp (hw 1)] with p hp
  exact squeeze_zero_norm' hp ((boxes R p).rpow one_pos)


end Corner.Cluster
