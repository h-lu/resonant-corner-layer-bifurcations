module
public import Resonant.Locality.Read

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Flatten
variable {τ : ι → ℝ} {X : ι → E N} {Y : ι → E N} {σ : ι → ℝ}

structure Linked (v : Normal) (d e : Data N) (D : Set (E N)) (U V : Family N) : Prop where
  left : Geometry d
  right : Geometry e
  label : Label d D
  label' : Label e D
  gap : JetEq D d.q e.q
  mean : JetEq D (Lap d.p) (Lap e.p)
  ref : Reference v d D U
  ref' : Reference v e D V

def Until (D : Set (E N)) (A B : Coeff N) (k : ℕ) := ∀ i < k, ∀ y ∈ D, A i y = B i y

def difference (d e : Data N) (U V : Family N) (k : ℕ) (y : E N) (h : ℝ) (x : E N) :=
  (stateAt d U h (y+h • x) - stateAt e V h (y+h • x)) / h^k

lemma state_limit (hd : Geometry d) (hD : Label d D) (hy : y ∈ D) (hu : Reference v d D U)
    (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => stateAt d U (τ i) (y+τ i • X i)) l (𝓝 (W₀ v d D y (height (d.normal y) x))) := by
  obtain ⟨Y,σ,hY,hs,he⟩ := ray hd hD hy hh hx
  obtain ⟨A,hA⟩ := hu.2.2.2.1
  rw [← hA.1 y (hD.1 hy)]
  apply (coefficient hA 0 (hD.1 hy) hY hs (he.mono fun _ hi => hD.1 hi.1) hh).congr'
  filter_upwards [he] with i hi
  simp only [hi.2,cutoff,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,div_one]

namespace Linked
variable (p : Linked v d e D U V)
include p

lemma symm : Linked v e d D V U :=
  ⟨p.right,p.left,p.label',p.label,fun x hx k => (p.gap x hx k).symm,
    fun x hx k => (p.mean x hx k).symm,p.ref',p.ref⟩

lemma atR (hy : y ∈ D) (r : ℝ) : d.atR y r = e.atR y r := by
  rw [Data.atR,Data.atR,(normals p.gap hy).2]

lemma leading (hy : y ∈ D) : W₀ v d D y = W₀ v e D y := by
  rw [W_value p.left p.label (p.label.1 hy),W_value p.right p.label' (p.label'.1 hy),
    (normals p.gap hy).1]

lemma expansion (hA : Expansion v d D U A) (hB : Expansion v e D V B)
    (h : Until D A B k) (hy : y ∈ D) (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => difference d e U V k y (τ i) (X i)) l
      (𝓝 ((A k y - B k y) (height (d.normal y) x))) := by
  obtain ⟨Y,σ,hY,hs,he⟩ := ray p.left p.label hy hh hx
  have hf := coefficient hA k (p.label.1 hy) hY hs (he.mono fun _ hi => p.label.1 hi.1) hh
  have hg := coefficient hB k (p.label'.1 hy) hY hs (he.mono fun _ hi => p.label'.1 hi.1) hh
  apply (hf.sub hg).congr'
  filter_upwards [he] with i hi
  have h₁ : cutoff A k (τ i) (Y i) (σ i) = cutoff B k (τ i) (Y i) (σ i) :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj) _ hi.1]
  rw [difference,hi.2,p.atR hi.1,h₁,← sub_div,sub_sub_sub_cancel_right]
end Linked
end Corner.Locality
