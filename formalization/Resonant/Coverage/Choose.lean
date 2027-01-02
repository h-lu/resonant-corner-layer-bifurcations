module
public import Resonant.Coverage.Range

@[expose] public noncomputable section
namespace Corner.Coverage
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames
open scoped Filter
variable {P Q : ι → Prop} {G : ℕ → ι → Prop} {A₂ : ℕ → ι → ChartData B k}

lemma Chosen.charts (H : Chosen R P G A₁ A₂ n)
    (hA : ∀ m, Charts (under R (G m)) β U c S₀ (A₂ m)) :
    Charts (under R P) β U c S₀ A₁ := by
  have hb := fun m => (hA m).1
  refine ⟨⟨H.glue (J := fun i A => Present β U c (R.h i) (S₀ i) A) (fun m _ => (hb m).present),
    H.cost (F := fun _ A => (A.sys 0).wR A.scale 0) (fun m _ => (hb m).zero),
    H.cost (F := fun _ A => (A.sys 0).frame) (fun m _ => (hb m).frame),
    H.cost (F := fun _ A => (A.sys 0).inv) (fun m _ => (hb m).inv),
    H.cost (F := fun _ A => (A.sys 0).error) (fun m _ => (hb m).error),
    H.cost (F := fun i _ => c (R.h i)) (fun m _ => (hb m).weight)⟩,?_⟩
  filter_upwards [(eventually_all_finite (finite_Iic n)).mpr (fun m _ => (hA m).2)] with l hl
  filter_upwards [(eventually_all_finite (finite_Iic n)).mpr hl] with q hq
  exact H.glue (J := fun i A =>
    ClusterSlice B.d U β.field c (R.h i) (R.h i) 0 l q (S₀ i) A.chart) hq

theorem choose {Z : Type} {f : ι → Z} {F : ℕ → ι → Z} {J : ι → Z → Prop}
    (hf : ∀ᶠ i in R.l, J i (f i))
    (hF : ∀ n, ∀ᶠ i in (under R (G n)).l, J i (F n i)) :
    ∃ A : ι → Z, (∀ᶠ i in R.l, J i (A i)) ∧ ∀ n, Chosen R (G n) G A F n := by
  let good := fun i n => G n i ∧ J i (F n i)
  let selected (i : ι) := if h : ∃ n, good i n then F (Nat.find h) i else f i
  refine ⟨selected,?_,fun n => ?_⟩
  · filter_upwards [hf] with i hi
    unfold selected
    split
    · exact (Nat.find_spec ‹∃ n, good i n›).2
    · exact hi
  · filter_upwards [under_iff.mp (hF n)] with i hi hn
    have hw : good i n := ⟨hn,hi hn⟩
    have hh : ∃ n, good i n := ⟨n,hw⟩
    refine ⟨Nat.find hh,Nat.find_min' hh hw,(Nat.find_spec hh).1,?_⟩
    exact dite_eq_left hh

theorem simultaneous (E : Setting β U c) (hr : 0 < r)
    (hs : ∀ᶠ i in R.l, BddAbove (S₀ i) ∧ WCount B.d U β.field c (R.h i) (S₀ i) k)
    (hg : ∀ n, ∃ a : ℝ, ∀ᶠ i in (under R (G n)).l,
      Static β U c (R.h i) (R.h i ^ a) r (S₀ i) k) :
    ∃ A : ι → ChartData B k, (∀ᶠ i in R.l, StaticFrames.Ready β U c (R.h i) (S₀ i) ((A i).basis 0)) ∧
      ∀ n, Charts (under R (G n)) β U c S₀ A := by
  obtain ⟨A,hA⟩ := fallback E hs
  have hm (n : ℕ) : ∃ A : ι → ChartData B k, Charts (under R (G n)) β U c S₀ A := by
    obtain ⟨a,ha⟩ := hg n
    exact StaticFrames.build (R := under R (G n)) (a := a) E hr ha
  choose F hF using hm
  obtain ⟨Z,hZ,hc⟩ := choose (G := G) (f := A) (F := F) (J := fun i A =>
    StaticFrames.Ready β U c (R.h i) (S₀ i) (A.basis 0)) hA (fun n => (hF n).ready)
  exact ⟨Z,hZ,fun n => (hc n).charts hF⟩

end Corner.Coverage
