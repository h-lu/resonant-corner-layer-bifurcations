module
public import Resonant.Orbit.Spectrum
public import Resonant.Centers.Law

@[expose] public noncomputable section
namespace Corner.Azimuth
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}


lemma count_mono {I K : Set ℝ} (hsub : I ⊆ K)
    (hi : CCount v M h m I i) (hj : CCount v M h m K j) : i ≤ j := by
  obtain ⟨a,e,ha,ho⟩ := hi.1
  exact hj.2 ⟨a,e,fun i => ⟨hsub (ha i).1,(ha i).2⟩,ho⟩

lemma ordered_le (ha : COrdered v M h m i a) (hb : COrdered v M h m j b) (hij : i ≤ j) :
    a ≤ b := by
  by_contra! h
  obtain ⟨_,p,q,hl,_,hp,_⟩ := ha
  obtain ⟨_,p',q',_,hr,_,hq⟩ := hb
  have := count_mono (Iic_subset_Iio.mpr h) hr hl
  omega

lemma unique (ha : COrdered v M h m i a) (hb : COrdered v M h m i b) : a = b :=
  le_antisymm (ordered_le ha hb le_rfl) (ordered_le hb ha le_rfl)

lemma complete {D : Realization v M h m} (R : Resolution D.prob) (hu : CMode v M h m a u) :
    ∃ i, R.val i = a := by
  have ht := D.classical_upper R (I := {a}) (bddAbove_singleton)
    (k := 1) (fun _ => a) (fun _ => u) (fun _ => ⟨rfl,hu⟩)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  by_contra! he
  have hz : R.val ⁻¹' {a} = ∅ := eq_empty_of_forall_notMem fun i => he i
  simp [hz] at ht

lemma occurrence (i : ℕ) : ∃ n s, modeIndex n s = i+1 := by
  by_cases hi : i = 0
  · exact ⟨0,false,by simp [modeIndex,hi]⟩
  rcases Nat.even_or_odd (i+1) with ⟨n,hn⟩|⟨n,hn⟩
  · exact ⟨n,false,by simp [modeIndex,show n ≠ 0 by omega]; omega⟩
  exact ⟨n,true,by simp [modeIndex,show n ≠ 0 by omega]; omega⟩

def translate (R : Resolution (P.problem 0)) (m : ℕ) : Resolution (P.problem m) where
  val i := R.val i + (h*m)^2
  vec := R.vec
  basis := R.basis
  mono _ _ hij := add_le_add_left (R.mono hij) _
  high := tendsto_atTop_mono (fun i => le_add_of_nonneg_right (sq_nonneg _)) R.high
  image := R.image
  eig i := by
    have ht := R.eig i
    simp only [Problem.Eigen,Strip.Bound.problem,Strip.operator,Meridian.plus,
      add_apply,smul_apply,Nat.cast_zero,mul_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Complex.ofReal_zero,zero_smul,
      add_zero] at ht
    change Strip.operator S M h m (R.vec i) = _
    rw [Strip.operator,Meridian.plus,add_apply,add_apply,ht,Complex.ofReal_add,add_smul]
    rfl


end Corner.Azimuth
