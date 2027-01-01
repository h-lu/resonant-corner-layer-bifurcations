module
public import Resonant.Inner.Region
public import Resonant.Inner.Jets

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

lemma other_reference (R : Regime ι) (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hU : Reference v d D U) (hV : Reference v d D V) {f : ι → Field N}
    (hs : ∀ᶠ i in R.l, Solves d (R.h i) (f i))
    (he : ∀ P : ℝ, ∀ᶠ i in R.l, SupLE d (f i - U (R.h i)) (R.h i ^ P))
    (P : ℝ) :
    ∀ᶠ i in R.l, SupLE d (f i - V (R.h i)) (R.h i ^ P) := by
  obtain ⟨n,hn⟩ := exists_nat_gt P
  have ho : Orders (n+2) 0 := ⟨by omega,le_rfl,zero_lt_one⟩
  have hp : P < 1 + m₀ (n+2) 0 := by
    simp only [m₀,zero_sub,sub_zero,one_mul,Nat.cast_add,Nat.cast_ofNat]
    linarith
  obtain ⟨a,ha⟩ := (Zoom.converse_single hd hv hl hU ho).exists
  obtain ⟨C,_,hc⟩ := Zoom.rate hd hv hl hV a ho
  filter_upwards [R.down.eventually ha,R.down.eventually hc,hs,he (1+m₀ (n+2) 0),
    negligible R C hp one_pos] with i hi ht hs he hc
  have hg := hi _ hs he
  rw [one_mul] at hc
  exact sup_increase (ht _ hg.2.1 hg.2.2) hc

lemma all_jets (R : Regime ι) (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hU : Reference v d D U) (hV : Reference v d D V)
    (he : ∀ P : ℝ, ∀ᶠ i in R.l, ∀ g, Layer d D a m θ (R.h i) g →
      SupLE d (g - U (R.h i)) (R.h i ^ P)) (k : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ g, Layer d D a m θ (R.h i) g →
      JetBound d g (V (R.h i)) k (R.h i ^ K) := by
  let S := across R (fun i => {g | Layer d D a m θ (R.h i) g})
  have hs : ∀ᶠ i in S.l, Solves d (S.h i) i.2 :=
    over_iff.mpr (Eventually.of_forall fun _ _ h => h.2.1.1)
  have hf := other_reference S hd hv hl hU hV hs (fun P => over_iff.mpr (he P))
  exact over_iff.mp (spatial_jets ⟨d,hd⟩ hV hs hf k K)

theorem flat (hv : Calibrated v) (hl : Label d D) (hw : w.valid)
    (hr : ∀ r, Box r → Geometry (p.dataAt d r) ∧ Reference v (p.dataAt d r) D
      (W (p.dataAt d r) D))
    (hu : ∀ z, Box (u z)) (hn : NearLayers p d D W w a m θ C) :
    InnerFlat v d D w (meanMap p d u) a m θ C := by
  intro z V hV k K _
  have h := hr _ (hu z)
  have hx := all_jets (a := a) (m := m) (θ := θ) (along (region w C)) h.1 hv hl h.2 hV
    (fun P => (hn P).mono fun _ hi => hi _ (hu z)) k K
  refine ⟨1,one_pos,?_⟩
  simp only [one_mul]
  exact from_region hw (C := C) (Q := fun h => ∀ g, Layer (p.dataAt d (u z)) D a m θ h g →
    JetBound d g (V h) k (h^K)) hx

end Corner.Inner
