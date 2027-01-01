module
public import Resonant.Travel.Region

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

structure Setup (v : Normal) (S : Set (Data N)) (U : Refs N) (a : ℝ) : Prop where
  refs : Nonempty (Sheet v S U)
  pos : 0 < a
  small : a ≤ 1
  low : ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
    Confined d D (U d D) a c h

lemma setup (H : Sheet v S U) : ∃ a, Setup v S U a := by
  obtain ⟨a,ha,c,hc,h⟩ := H.confine
  exact ⟨min a 1,⟨H⟩,lt_min ha one_pos,min_le_right ..,c,hc,
    h.mono fun _ hi _ hd _ hD _ hx hz =>
      hi _ hd _ hD _ hx (hz.trans (by gcongr; exact min_le_left ..))⟩

lemma Setup.le (H : Setup v S U a) (hb : 0 < b) (h : b ≤ a) : Setup v S U b := by
  obtain ⟨c,hc,he⟩ := H.low
  exact ⟨H.refs,hb,h.trans H.small,c,hc,he.mono fun _ hi _ hd _ hD _ hx hz =>
    hi _ hd _ hD _ hx (hz.trans (by gcongr))⟩

lemma Setup.data (H : Setup v S U a) : SmoothCompactData S := H.refs.some.smooth

structure Trial (R : Regime ι) (v : Normal) (S : Set (Data N)) (U : Refs N)
    (a : ℝ) (δ : Line) (B : ι → Base N) (D : ι → Set (E N)) (F : ι → Family N) : Prop where
  setup : Setup v S U a
  flat : Flat δ
  mem : ∀ᶠ i in R.l, (B i).d ∈ S
  label : ∀ᶠ i in R.l, Label (B i).d (D i)
  chosen : ∀ᶠ i in R.l, Chosen (B i).d (U (B i).d (D i)) (R.h i) δ (F i (R.h i))

abbrev closed (B : ι → Base N) := fun i => (B i).d.closed
abbrev domain (B : ι → Base N) := fun i => (B i).d.Ω
abbrev potential (R : Regime ι) (B : ι → Base N) (F : ι → Family N) :=
  fun i => Z (B i).d (F i) (R.h i)
abbrev reference (U : Refs N) (B : ι → Base N) (D : ι → Set (E N)) :=
  fun i => U (B i).d (D i)
abbrev drift (R : Regime ι) (U : Refs N) (B : ι → Base N) (D : ι → Set (E N)) :=
  fun i => Virial.drift (B i).d (U (B i).d (D i)) (R.h i)

namespace Trial
variable (H : Trial R v S U a δ B D F)
include H

lemma across {κ : Type} (A : ι → Set κ) :
    Trial (RankOne.across R A) v S U a δ (B ∘ Prod.fst) (D ∘ Prod.fst) (F ∘ Prod.fst) :=
  ⟨H.setup,H.flat,(range_fst R A).eventually H.mem,(range_fst R A).eventually H.label,
    (range_fst R A).eventually H.chosen⟩

lemma regular : ∀ᶠ i in R.l, ClassicalField (B i).d (F i (R.h i)) ∧
    ∃ g, Smooth (B i).d.closed g ∧ Same (B i).d (F i (R.h i)) g := by
  filter_upwards [H.mem,H.label,H.chosen,R.down.eventually H.setup.refs.some.regular]
    with i hm hl hc hr
  exact hc.reg (B i).ok (hr _ hm _ hl).1

lemma close : Bound R true (closed B) (fun i =>
    potential R B F i - potential R B (reference U B D) i) := by
  refine rapidly.mpr fun K => ?_
  filter_upwards [H.chosen,R.down.eventually (flat_two H.flat K),R.pos] with i hc ht hp x hx
  exact (hc.close hp hx).trans ht

lemma confined : ∃ c > 0, ∀ᶠ i in R.l, ∀ x ∈ (B i).d.closed,
    Z (B i).d (F i) (R.h i) x ≤ 2*a → x ∈ strip (B i).d (D i) (c*R.h i) := by
  obtain ⟨c,hc,h⟩ := H.setup.low
  refine ⟨c,hc,?_⟩
  filter_upwards [H.mem,H.label,R.down.eventually h,rapidly.mp H.close 1,
    R.zero.eventually (Iic_mem_nhds H.setup.pos)] with i hm hl hi he ht x hx hz
  have hh := he x hx
  rw [Pi.sub_apply,Real.rpow_one] at hh
  apply hi _ hm _ hl x hx
  unfold potential reference at hh
  linarith [(abs_le.mp hh).1,show R.h i ≤ a from ht,H.setup.pos]

end Trial

end Corner.Travel
