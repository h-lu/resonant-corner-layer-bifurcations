module
public import Resonant.Azimuth.Order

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


structure Spectrum (v : Normal) (M : Cylinder) (h : ℝ) where
  val : ℕ → ℝ
  mono : Monotone val
  high : Tendsto val atTop atTop
  ordered : ∀ m i : ℕ, COrdered v M h m (i+1) (val i + (h*m)^2)
  covers : ∀ m a u, CMode v M h m a u → ∃ i, val i + (h*m)^2 = a
  count : ∀ m (I : Set ℝ), BddAbove I →
    CCount v M h m I ((fun i => val i + (h*m)^2) ⁻¹' I).ncard

theorem spectrum (hv : Calibrated v) (hd : Strip.Valid M h) : Nonempty (Spectrum v M h) := by
  obtain ⟨S,hs⟩ := scale hv.1
  let b := hd.bound S
  obtain ⟨R⟩ := resolve (b.problem 0)
  refine ⟨R.val,R.mono,R.high,?_,?_,?_⟩
  · intro m
    let D := b.data hs m
    let E : Resolution D.prob := translate (P := b) R m
    choose e he hu using D.entry E (Orbit.regular b m)
    exact D.ordered E he (orth_fields E.basis hu)
  · intro m a u hu
    exact complete (D := b.data hs m) (translate (P := b) R m) hu
  intro m I hI
  let D := b.data hs m
  let E : Resolution D.prob := translate (P := b) R m
  choose e he hu using D.entry E (Orbit.regular b m)
  exact D.count E hI he (orth_fields E.basis hu)

lemma index_pos (n : ℕ) (s : Bool) : 0 < modeIndex n s := by
  unfold modeIndex
  split_ifs <;> omega

def Spectrum.label (R : Spectrum v M h) (n m : ℕ) (s : Bool) :=
  R.val (modeIndex n s - 1) + (h*m)^2

lemma Spectrum.labels (R : Spectrum v M h) (n m : ℕ) (s : Bool) :
    COrdered v M h m (modeIndex n s) (R.label n m s) := by
  have ho := R.ordered m (modeIndex n s - 1)
  rw [Nat.sub_add_cancel (index_pos n s)] at ho
  exact ho

lemma exists_levels (hv : Calibrated v) (hm : ModelSmooth M) : ∃ L, Enumerates v M L := by
  let L : Levels := fun h =>
    if hd : Strip.Valid M h then (spectrum hv hd).some.label else 0
  refine ⟨L,?_⟩
  filter_upwards [Strip.valid hm] with h hd
  simp only [L,dite_eq_left hd]
  exact Spectrum.labels _



structure Exact (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) : Prop where
  ordered : ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)
  shift : ∀ n m l s, L h n m s - L h n l s = h^2*((m:ℝ)^2-(l:ℝ)^2)
  covers : ∀ m a u, CMode v M h m a u → ∃ n s, L h n m s = a

theorem exact_levels (hv : Calibrated v) (hm : ModelSmooth M) (he : Enumerates v M L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Exact v M L h := by
  filter_upwards [Strip.valid hm,he] with h hd ho
  obtain ⟨R⟩ := spectrum hv hd
  have heq : ∀ n m s, L h n m s = R.label n m s :=
    fun n m s => unique (ho n m s) (R.labels n m s)
  refine ⟨ho,?_,?_⟩
  · intro n m l s
    rw [heq,heq,Spectrum.label,Spectrum.label]
    ring
  intro m a u hu
  obtain ⟨i,hi⟩ := R.covers m a u hu
  obtain ⟨n,s,hn⟩ := occurrence i
  exact ⟨n,s,by rw [heq,Spectrum.label,hn,Nat.add_sub_cancel,hi]⟩


end Corner.Azimuth
