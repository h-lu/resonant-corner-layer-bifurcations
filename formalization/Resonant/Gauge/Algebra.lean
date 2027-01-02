module
public import Resonant.Gauge.Symbol

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


variable {v : ι → ℝ}
lemma regular.near (h : regular V x) (s : ℝ) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k:ℕ∞ω) (V y) s := by
  have hh := ((h s).of_le (show (k:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hp : ContinuousAt (fun y => (y,s)) x := continuousAt_id.prodMk continuousAt_const
  exact (hp.eventually hh).mono fun y hy => hy.comp (f := fun t => (y,t)) s
    (contDiffAt_const.prodMk contDiffAt_id)

namespace Weighted
lemma change (h : Weighted w a F) (he : ∀ i, w i = v i) : Weighted v a F :=
  (funext he : w = v) ▸ h

lemma scalar {B : ι → X → ℝ} (h : Weighted w a B) (r : ℝ) :
    Weighted w a (fun i z => r*B i z) :=
  ((unit (Tame.const r a)).mul h).change fun _ => one_mul _

lemma sum {I : Finset κ} {B : κ → ι → X → ℝ}
    (hw : ∀ i, 0 < w i) (h : ∀ j ∈ I, Weighted w a (B j)) :
    Weighted w a (fun i z => ∑ j ∈ I, B j i z) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine restore hw ?_
    simp only [show (fun _ : X => (0:ℝ)) = 0 from rfl,smul_zero]
    exact Tame.const 0 _
  | @insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).plus
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

end Weighted

namespace Growth
lemma plus (h : Growth a m W) (h' : Growth a m H) : Growth a m (W+H) := by
  refine of_weight (fun i s => (h.smooth i s).add (h'.smooth i s)) fun k => ?_
  refine (((h.reindex (Prod.fst (β := ℝ))).weight k Prod.snd).plus
    ((h'.reindex Prod.fst).weight k Prod.snd)).congr ?_
  rintro ⟨i,s⟩
  filter_upwards [(h.smooth i).near s k,(h'.smooth i).near s k] with y hy hy'
  exact iteratedDeriv_add hy hy'

lemma multiply (h : Growth a m W) (h' : Growth a l H) : Growth a (m+l) (W*H) := by
  refine of_weight (fun i s => (h.smooth i s).mul (h'.smooth i s)) fun k => ?_
  let B (j : ℕ) (z : ι × ℝ) (y : X) :=
    (k.choose j : ℝ) * (rd (W z.1) j y z.2 * rd (H z.1) (k-j) y z.2)
  have hh (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      Weighted (fun z : ι × ℝ => br (m+l-k) z.2) (fun z => a z.1) (B j) := by
    have h₀ := ((h.reindex (Prod.fst (β := ℝ))).weight j Prod.snd).mul
      ((h'.reindex Prod.fst).weight (k-j) Prod.snd)
    refine (h₀.scalar (k.choose j)).change fun z => ?_
    have := Finset.mem_range.mp hj
    simp only [Pi.mul_apply,br]
    rw [← zpow_add₀ (by positivity : (1+|z.2|:ℝ) ≠ 0),show m-(j:ℤ)+(l-((k-j:ℕ):ℤ)) =
      m+l-k by omega]
  refine (Weighted.sum (fun _ => br_pos ..) hh).congr ?_
  rintro ⟨i,s⟩
  filter_upwards [(h.smooth i).near s k,(h'.smooth i).near s k] with y hy hy'
  simp only [Pi.mul_apply,rd,iteratedDeriv_mul hy hy',B,mul_assoc]

end Growth


end Corner.Gauge
