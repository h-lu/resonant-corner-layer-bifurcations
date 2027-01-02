module
public import Resonant.Locality.Retain

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open Crossing Isolate RankOne
variable {H : ℕ → ℝ} {I : ℕ → ℕ} {L A : ℝ} {Y₀ W₀ : ℕ → Field N} {α₀ β₀ : ℕ → ℝ}

def Offset (d e : Data N) (U V : Family N) (H : ℕ → ℝ) (L : ℝ) :=
  ∀ᶠ i in atTop, ∀ n : ℕ, Count e (H i) (V (H i)) (Iio (-(H i^L/2))) n →
    Count d (H i) (U (H i)) (Iio (-(H i^L))) n

lemma Linked.bridge (P : Linked v B.d B'.d D U V) (hv : Calibrated v) :
    ∃ a, a ≤ 1/2 ∧ Bridge v B B' D U V U V univ a := by
  obtain ⟨a,ha,ha'⟩ := confine B.ok hv P.label P.ref
  obtain ⟨b,hb,hb'⟩ := confine B'.ok hv P.label' P.ref'
  have h₁ : Site v B D U U univ a := ⟨P.label,P.ref,Or.inl rfl,ha,ha'⟩
  have h₂ : Site v B' D V V univ b := ⟨P.label',P.ref',Or.inl rfl,hb,hb'⟩
  let c := min (min a b) (1/2)
  have hc : 0 < c := by unfold c; positivity
  exact ⟨c,min_le_right ..,hv,P,h₁.lower hc ((min_le_left ..).trans (min_le_left ..)),
    h₂.lower hc ((min_le_left ..).trans (min_le_right ..))⟩

lemma Bridge.isolated (P : Bridge v B B' D U V U V univ a) (ha : a ≤ 1/2)
    (hi : Isolated B.d U H L A 2) :
    Isolated B'.d V H L A (3/2) ∧ Offset B.d B'.d U V H L := by
  obtain ⟨I,b,Y,hb,ht⟩ := anchors B P.left.ref.1 hi
  obtain ⟨h₀,h₁⟩ := P.carry ha hi.1 hi.2.1 hb ht
  refine ⟨⟨hi.1,hi.2.1,hi.2.2.1,_,h₀,?_⟩,?_⟩
  · filter_upwards [h₁] with i he
    obtain ⟨hm,hg,ψ,hψ,hl⟩ := he
    refine ⟨ψ,hψ,hm.count,fun c hc hn => ?_,hl⟩
    obtain ⟨j,rfl⟩ := hm.reg.occurs hc
    exact hg j (fun he => hn (by rw [he]; rfl))
  filter_upwards [ht,h₁,small (flat_centers hi.1 h₀) L
    (show (0:ℝ) < 1/8 by norm_num)] with i ht he hp n hn
  have hh := Real.rpow_pos_of_pos (hi.1.1 i) L
  rw [Real.norm_eq_abs] at hp
  change |level B' V (I i) (H i)| < 1/8 * H i^L at hp
  have hm : Margin B' V (H i) (I i) (H i^L) :=
    ⟨he.1.reg,hh,by linarith,fun j hj => by linarith [he.2.1 _ hj]⟩
  have hne : n = I i := IsGreatest.unique hn hm.below
  exact hne.symm ▸ ht.count

lemma weaken_isolated (hi : Isolated d U H L A a) (h : b ≤ a) : Isolated d U H L A b := by
  obtain ⟨hh,hL,hA,c,hc,he⟩ := hi
  refine ⟨hh,hL,hA,c,hc,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨ψ,hψ,hc,hg,hm⟩ := hi
  have hp := (hh.1 i).le
  exact ⟨ψ,hψ,hc,fun x hx hn => (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg hp _)).trans (hg x hx hn),
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp _)).trans hm⟩

theorem Linked.isolated (P : Linked v d e D U V) (hv : Calibrated v)
    (hi : Isolated d U H L A 2) :
    Isolated e V H L A 1 ∧ Offset d e U V H L := by
  obtain ⟨a,ha,hb⟩ := Linked.bridge (B := ⟨d,P.left⟩) (B' := ⟨e,P.right⟩) P hv
  obtain ⟨h,h'⟩ := hb.isolated ha hi
  exact ⟨weaken_isolated h (by norm_num),h'⟩

end Corner.Locality
