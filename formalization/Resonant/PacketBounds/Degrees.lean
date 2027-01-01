module
public import Resonant.PacketBounds.Bounded

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne GraphBounds


def frequencies (h C : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌈C/h⌉₊:ℤ)) (⌈C/h⌉₊:ℤ)

lemma member : m ∈ frequencies h C ↔ m.natAbs ≤ ⌈C/h⌉₊ := by
  rw [frequencies,Finset.mem_Icc]
  omega

lemma Bounded.off (hu : Bounded h C u) (hh : 0 < h) (j : Fin r)
    (hm : m ∉ frequencies h C) : u j m = 0 := by
  have ht := lt_of_not_ge (mt member.mpr hm)
  have he : (⌈C/h⌉₊:ℝ) < (m.natAbs:ℝ) := by exact_mod_cast ht
  exact hu j m ((div_lt_iff₀' hh).mp ((Nat.le_ceil _).trans_lt he))

lemma frequency_bound (hh : 0 < h) (hc : 0 ≤ C) (hm : m ∈ frequencies h C) :
    (m.natAbs:ℝ) ≤ C/h+1 :=
  (Nat.cast_le.mpr (member.mp hm)).trans (Nat.ceil_lt_add_one (div_nonneg hc hh.le)).le

lemma card (h C : ℝ) : (frequencies h C).card = 2 * ⌈C/h⌉₊ + 1 := by
  rw [frequencies,Int.card_Icc]
  omega

lemma freq_growth (R : Regime ι) (hc : 0 ≤ C) :
    Growth R (fun i => C / R.h i + 1) := by
  have h₀ : Growth R (fun i => R.h i ^ (-1:ℝ)) := Rate.power R (-1)
  simpa only [div_eq_mul_inv,Real.rpow_neg_one] using
    ((Variation.Growth.const hc).mul h₀ R.scale).add (Variation.Growth.const zero_le_one) R.scale

lemma count (R : Regime ι) (hc : 0 ≤ C) :
    Growth R (fun i => ((frequencies (R.h i) C).card:ℝ)) := by
  apply GraphBounds.grow_le (((Variation.Growth.const (show (0:ℝ) ≤ 2 by norm_num)).mul
    (freq_growth R hc) R.scale).add (Variation.Growth.const zero_le_one) R.scale)
    (Eventually.of_forall fun _ => by positivity)
  filter_upwards [R.pos] with i hi
  rw [card]
  push_cast
  linarith [Nat.ceil_lt_add_one (div_nonneg hc hi.le)]

def degrees (R : Regime ι) : Regime (ι × ℤ) := across R (fun _ => univ)

lemma degrees_iff {p : ι × ℤ → Prop} :
    (∀ᶠ x in (degrees R).l, p x) ↔ ∀ᶠ i in R.l, ∀ m : ℤ, p (i,m) := by
  simp only [degrees,over_iff,mem_univ,forall_const]

lemma first (R : Regime ι) : Tendsto Prod.fst (degrees R).l R.l :=
  range_fst R _

lemma into (ht : Tendsto σ T.l R.l) (m : κ → ℤ) :
    Tendsto (fun x => (σ x,m x)) T.l (degrees R).l := by
  intro s hs
  have hh := degrees_iff.mp (show ∀ᶠ x in (degrees R).l, x ∈ s from hs)
  exact (ht.eventually hh).mono fun x hx => hx (m x)

lemma grow_pull (hk : Growth R K) (ht : Tendsto σ T.l R.l) (he : ∀ i, T.h i = R.h (σ i)) :
    Growth T (fun i => K (σ i)) := by
  obtain ⟨C,hC,k,hb⟩ := hk
  refine ⟨C,hC,k,?_⟩
  filter_upwards [ht.eventually hb] with i hi
  rwa [he]

lemma local_pull (hf : Local R F) (ht : Tendsto σ T.l R.l) (he : ∀ i, T.h i = R.h (σ i)) :
    Local T (fun i => F (σ i)) := by
  obtain ⟨C,hC,K,hk,hd⟩ := hf.decay
  exact ⟨⟨ht.eventually hf.rapid,fun s => grow_pull (σ := σ) (hf.growth s) ht he⟩,
    C,hC,_,grow_pull hk ht he,ht.eventually hd⟩

end Corner.PacketBounds
