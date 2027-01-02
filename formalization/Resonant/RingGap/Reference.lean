module
public import Resonant.RingGap.Sweep

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}

lemma anchor (B : Base N) (hU : SmoothN B.d U) (hs : Annulus.Start B.d U H ν Ψ₀ L γ) :
    ∃ J : ℕ → ℕ, ∀ᶠ i in atTop, Anchor B U (H i) L γ (J i) (ν i) (Ψ₀ i) := by
  apply select_eventually (P := fun i j => Anchor B U (H i) L γ j (ν i) (Ψ₀ i))
  filter_upwards [hs.mode,regular_at B hU hs.down,
    small (flat_centers hs.down hs.flat) L (show (0:ℝ) < 1/8 by norm_num)] with i hi hr hh
  obtain ⟨j,hj⟩ := one_index hr.spectrum hi.2.1
  have he : level B U j (H i) = ν i := (hr.level j).trans ((hj j).mpr rfl)
  refine ⟨j,hr,he,hi.1,?_,fun k hk => hi.2.2.1 _ (hr.ordered k).1 ?_,hi.2.2.2⟩
  · rw [Real.norm_eq_abs,one_div_mul_eq_div] at hh
    exact hh
  rw [hr.level]
  exact mt (hj k).mp hk

lemma center (hm : Margin B V h i (2*r)) (hψ : Mode B.d h (V h) (level B V i h) ψ)
    (he : h^L = r) (hl : h^γ ≤ cube B.d ψ) :
    Center B V h i L γ (sample B ψ) := by
  have hu := read_sample B (classical_cont hψ.1)
  exact ⟨hm.reg,simple_of_mode hm.reg hm.count hψ hu,hl.trans_eq (pair_cube hu).symm,
    fun j hj => by linarith [hm.away j hj,hm.pos]⟩

variable {Y₀ : ℕ → Field N} {hh : Down H}

structure Background (B : Base N) (U V : Family N) (D : Set (E N)) (H : ℕ → ℝ)
    (L γ : ℝ) (Ψ₀ : ℕ → Field N) (J : ℕ → ℕ) (Y₀ : ℕ → Field N) : Prop where
  down : Down H
  pos : 0 < L
  gamma : 0 < γ
  value : Cost (centers down) true (fun i => level B V (J i) (H i))
  near : Cost (centers down) true (fun i => sample B (Ψ₀ i) - sample B (Y₀ i))
  event : ∀ᶠ i in atTop, Count B.d (H i) (U (H i)) (Iio (-(H i ^ L))) (J i) ∧
    ClassicalField B.d (Ψ₀ i) ∧ Stable B D V (H i) L (J i) ∧
    Center B V (H i) (J i) L γ (sample B (Y₀ i)) ∧
    3/2*H i^γ ≤ moment (sample B (Y₀ i))



lemma background (hv : Calibrated v) (hl : Label B.d D)
    (hU : Reference v B.d D U) (hV : Reference v B.d D V)
    (hs : Annulus.Start B.d U H ν Ψ₀ L γ) :
    ∃ J Y₀, Background B U V D H L γ Ψ₀ J Y₀ := by
  have hlk : Linked v B.d B.d D U V :=
    ⟨B.ok,B.ok,hl,hl,fun _ _ _ => rfl,fun _ _ _ => rfl,hU,hV⟩
  obtain ⟨a,ha,T⟩ := Linked.bridge (B := B) (B' := B) hlk hv
  obtain ⟨J,hJ⟩ := anchor B hU.1 hs
  obtain ⟨W,hW⟩ := T.align_centers ha hs.down hs.pos hJ
  obtain ⟨hc,hg⟩ := T.carry ha hs.down hs.pos hs.flat hJ
  obtain ⟨c,hc',h₁⟩ := exists_between B.ok.tube.1
  obtain ⟨b,hb,h₂⟩ := exists_between hc'
  obtain ⟨f,hf⟩ := cut B.ok hl hb h₂ h₁
  let Z := choice (band B.d D b) Ψ₀ W
  let Y₀ := fun i => Z i • W i
  have h₃ : Cost (centers hs.down) true (fun i => level B V (J i) (H i)) := flat_centers hs.down hc
  have h₄ := stable hV hv hl hs.pos h₃ (hg.mono fun _ h => h.2.1)
  refine ⟨J,Y₀,hs.down,hs.pos,hs.gamma,h₃,?_,?_⟩
  · refine ((hW.left.loss hf).add (hW.sup hf hf)).congr ?_
    filter_upwards [hW.event] with i hi
    unfold Y₀ Z Locality.delta
    rw [sample_scale _ (classical_cont hi.2.2.1),sample_loss B hf.reg.continuous
      (classical_cont hi.2.1.1),sub_add_sub_cancel]
  filter_upwards [hJ,hg,hW.event,h₄,
    small (hW.cubic_close hf hf) γ (by norm_num : (0:ℝ) < 1/2)] with i hi hj hw h₅ hl'
  obtain ⟨hm,he⟩ := sign_mode hw.2.2 (show |Z i| = 1 from sign_abs ..)
  have hlower : 3/2*H i^γ ≤ cube B.d (Y₀ i) := by
    rw [show cube B.d (Y₀ i) = _ from he]
    rw [Real.norm_eq_abs] at hl'
    dsimp only [centers] at hl'
    exact show 3/2*H i^γ ≤ choice (band B.d D b) Ψ₀ W i * cube B.d (W i) by
      linarith only [hi.lower,(abs_lt.mp hl').2]
  refine ⟨hi.count,hi.mode.1,h₅,center hj.1 hm rfl
    (by linarith only [hlower,Real.rpow_pos_of_pos (hs.down.1 i) γ]),?_⟩
  exact hlower.trans_eq (pair_cube (read_sample B (classical_cont hm.1))).symm


end Corner.RingGap
