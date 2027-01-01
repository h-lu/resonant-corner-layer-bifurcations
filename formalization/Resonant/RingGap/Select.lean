module
public import Resonant.RingGap.Near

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
variable {Y₀ : ℕ → Field N} {ξ : ι → X B} {ρ : ι → ℕ} {hh : Down H}

structure Located (B : Base N) (D : Set (E N)) (V F : Family N)
    (h L γ : ℝ) (i : ℕ) (ψ φ : Field N) (ε : ℝ) : Prop where
  reg : At B F h
  remote : Remote B.d D h (V h) (F h)
  mode : Mode B.d h (F h) (level B F i h) φ
  small : |level B F i h| ≤ ε
  near : norm₂ B.d (φ - ψ) ≤ ε
  lower : h^γ ≤ cube B.d φ
  count : Count B.d h (F h) (Iio (-(h^L))) i
  margin : Margin B F h i (h^L)
  gap : ∀ j, j ≠ i → 5/4*h^L < |level B F j h|

lemma selection (hV : Reference v B.d D V) (hv : Calibrated v) (hl : Label B.d D)
    (hg : Background B U V D H L γ Ψ₀ J Y₀)
    (ht : Tendsto ρ R.l atTop) (hr : ∀ i, R.h i = H (ρ i))
    (hf : ∀ᶠ i in R.l, At B (Y i) (R.h i) ∧ Remote B.d D (R.h i) (V (R.h i)) (Y i (R.h i)))
    (K : ℝ) :
    ∀ᶠ i in R.l, ∃ φ, Located B D V (Y i) (R.h i) L γ (J (ρ i)) (Ψ₀ (ρ i)) φ (R.h i ^ K) := by
  let l := fun i => level B (Y i) (J (ρ i)) (R.h i)
  let z := fun i => sample B (Y₀ (ρ i))
  have he := ht.eventually hg.event
  have hs : ∀ᶠ i in R.l, Stable B D V (R.h i) L (J (ρ i)) :=
    he.mono fun i hi => hr i ▸ hi.2.2.1
  have hz : ∀ᶠ i in R.l, Center B V (R.h i) (J (ρ i)) L γ (z i) :=
    he.mono fun i hi => hr i ▸ hi.2.2.2.1
  have hc : Cost R true (fun i => level B V (J (ρ i)) (R.h i)) :=
    (RankOne.pull hg.value ht hr).congr (Eventually.of_forall fun i => by dsimp only; rw [hr])
  have ha : Cost R true l := retained hV hv hl hg.pos hc hs hf
  obtain ⟨Ψ,hΨ⟩ := select_eventually (P := fun i φ => Mode B.d (R.h i) (Y i (R.h i)) (l i) φ ∧
    0 ≤ pair B (z i) (sample B φ)) (by
      filter_upwards [hf] with i hi
      obtain ⟨φ,hφ⟩ := (hi.1.ordered (J (ρ i))).1
      exact signed hφ (z i))
  have hp : Packet B R D V L (fun i => Y i (R.h i)) l Ψ :=
    ⟨hg.pos,by
      filter_upwards [hs,hf,hΨ] with i hi hh hm
      exact ⟨hh.2,(hi.keep hh.1 hh.2).le,hm.1⟩⟩
  have hd := hp.near hV hv hl hc ha hz (hΨ.mono fun _ hi => hi.2)
  have hn := (hd.sub (RankOne.pull hg.near ht hr)).clm (emb B)
  simp only [z,sub_sub_sub_cancel_right] at hn
  obtain ⟨δ,hδ,hv'⟩ := interval B hV.1
  have hm := moment_change (center_bound hv' hδ hV.2.2.1 hc hz) hd
  filter_upwards [he,hs,hf,hΨ,ha K,hn K,Isolate.small ha L (by norm_num : (0:ℝ) < 1/8),
    Isolate.small hm γ (by norm_num : (0:ℝ) < 1/2)] with i hi hs hf hψ hk hn hc hm
  rw [Real.norm_eq_abs,one_div_mul_eq_div] at hc
  have h₀ := Real.rpow_pos_of_pos hf.1.pos L
  have h₁ := hs.away hf.1 hf.2
  refine ⟨Ψ i,hf.1,hf.2,hψ.1,hk,?_,?_,hs.below hf.1 hf.2,
    ⟨hf.1,h₀,hc,fun j hj => by linarith only [h₀,h₁ _ hj]⟩,h₁⟩
  · rw [norm_eq ((read_sample B (classical_cont hψ.1.1)).sub
      (read_sample B (classical_cont hi.2.1)))]
    exact hn
  rw [← pair_cube (read_sample B (classical_cont hψ.1.1))]
  change R.h i ^ γ ≤ moment (sample B (Ψ i))
  have he' : 3/2*R.h i^γ ≤ moment (z i) := hr i ▸ hi.2.2.2.2
  rw [Real.norm_eq_abs] at hm
  linarith only [he',(abs_lt.mp hm).1]


end Corner.RingGap
