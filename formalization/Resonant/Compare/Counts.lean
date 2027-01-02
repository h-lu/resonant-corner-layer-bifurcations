module
public import Resonant.Compare.Stability

@[expose] public noncomputable section
namespace Corner.Compare
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
open Folds Reduce
variable {B₀ : Base N} {i j k m₀' : ℕ} {f₀ g₀ : Field N}

lemma surface_mono {I J : Set ℝ} (hIJ : I ⊆ J)
    (hi : SurfaceCount v d D W h I i) (hj : SurfaceCount v d D W h J j) : i ≤ j := by
  obtain ⟨b,e,hb,he⟩ := hi.1
  exact hj.2 ⟨b,e,fun k => ⟨hIJ (hb k).1,(hb k).2⟩,he⟩

lemma inertia (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d u) :
    ∃ n z, Inertia d h u n z ∧ Count d h u (Iic 0) (n+z) := by
  obtain ⟨A⟩ := resolution (N := N) ⟨d,hd⟩ hh hu
  have hn := A.count (bddAbove_Iio (a := (0:ℝ)))
  have hz := A.count (bddAbove_singleton (a := (0:ℝ)))
  have ht := A.count (bddAbove_Iic (a := (0:ℝ)))
  have he : Disjoint (A.val ⁻¹' Iio 0) (A.val ⁻¹' {0}) :=
    disjoint_left.mpr fun _ hi hj => (show _ < (0:ℝ) from hi).ne hj
  rw [← Iio_union_right,preimage_union,ncard_union_eq he (A.finite bddAbove_Iio)
    (A.finite bddAbove_singleton),Iio_union_right] at ht
  exact ⟨_,_,⟨hn,hz⟩,ht⟩

lemma lower_count (hp : 0 < b) (hc : 0 ≤ c) (hb : ε < b) (he : CompareAt v d D W h c ε u)
    (hs : SurfaceCount v d D W h (Iic (-b)) i) (hn : Count d h u (Iio 0) n) :
    i ≤ n := by
  by_contra! hi
  obtain ⟨l,a,ho,ha,hclose⟩ := he (n+1) (Nat.succ_pos _)
  have h₁ : a ≤ -b := by
    by_contra! hx
    obtain ⟨_,_,_,hs',_,hl,_⟩ := ha
    exact Nat.not_le_of_lt hl ((Nat.succ_le_of_lt hi).trans
      (surface_mono (Iic_subset_Iio.mpr hx) hs hs'))
  have h₂ : 0 ≤ l := by
    by_contra! hx
    obtain ⟨_,_,_,_,hm,_,hl⟩ := ho
    exact (Nat.lt_irrefl n) (hl.trans (count_mono (Iic_subset_Iio.mpr hx) hm hn))
  have ht := (abs_le.mp (hclose (min_le_of_right_le (by linarith)))).2
  linarith

lemma upper_count (hc : 0 ≤ c) (hb : ε < b) (he : CompareAt v d D W h c ε u)
    (hs : SurfaceCount v d D W h (Iic b) i) (hn : Count d h u (Iic 0) n) :
    n ≤ i := by
  by_contra! hi
  obtain ⟨l,a,ho,ha,hclose⟩ := he (i+1) (Nat.succ_pos _)
  have h₁ : b < a := by
    by_contra! hx
    obtain ⟨_,_,_,_,hs',_,hl⟩ := ha
    exact (Nat.lt_irrefl i) (hl.trans (surface_mono (Iic_subset_Iic.mpr hx) hs' hs))
  have h₂ : l ≤ 0 := by
    by_contra! hx
    obtain ⟨_,_,_,hm,_,hl,_⟩ := ho
    exact Nat.not_le_of_lt hl ((Nat.succ_le_of_lt hi).trans
      (count_mono (Iic_subset_Iio.mpr hx) hn hm))
  have ht := (abs_le.mp (hclose (min_le_of_left_le (h₂.trans hc)))).1
  linarith



def Bracket (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N) (h b K : ℝ) :=
  ∃ i j, SurfaceCount v d D W h (Iic (-b)) i ∧ SurfaceCount v d D W h (Iic b) j ∧
    leading v d D h - K ≤ (i:ℝ) ∧ (j:ℝ) ≤ leading v d D h + K

lemma bracket (hd : Geometry d) (hu : Solves d h u)
    (hp : 0 < b) (hc : 0 ≤ c) (hb : ε < b) (he : CompareAt v d D W h c ε u)
    (hs : Bracket v d D W h b K) : BothCounts v d D h u K := by
  obtain ⟨n,z,hn,ht⟩ := inertia hd hu.1 hu.2.1
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := hs
  have ho : (i:ℝ) ≤ n := by exact_mod_cast lower_count hp hc hb he hi hn.1
  have ha : (n:ℝ) + z ≤ j := by exact_mod_cast upper_count hc hb he hj ht
  have hz : 0 ≤ (z:ℝ) := by positivity
  refine ⟨n,z,hn,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith


end Corner.Compare
