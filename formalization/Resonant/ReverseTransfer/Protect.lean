module
public import Resonant.ReverseTransfer.Packets

@[expose] public noncomputable section
namespace Corner.ReverseTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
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
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer
variable {l₀ : ι → Fin m → ℝ} {f₀ : ι → Fin m → Field N}
    {w₀ y₀ : ι → Fin m → Packet r₀} {ℓ : ι → ℝ}

def Protected (β : Weight B) (U : Family N) (v : Normal) (M : Fin r₀ → Cylinder)
    (S h d : ℝ) :=
  ∀ l f, WMode B.d U β.field (density N) h l f → |l| ≤ 2*S →
    ∃ a u, MMode v M h a u ∧ |a-l| < d

lemma select₂ {Y Z : Type} [Nonempty Y] [Nonempty Z] {P : ι → Y → Z → Prop}
    {l : Filter ι} (hp : ∀ᶠ i in l, ∃ y z, P i y z) :
    ∃ (y : ι → Y) (z : ι → Z), ∀ᶠ i in l, P i (y i) (z i) := by
  obtain ⟨y,z,_,h⟩ := Cluster.eventually_choose (P := fun i y z (_ : Unit) => P i y z)
    (hp.mono fun _ ⟨y,z,h⟩ => ⟨y,z,(),h⟩)
  exact ⟨y,z,h⟩

lemma avoid_bad {P : ι → Prop} (he : ∀ᶠ _i in (under R (fun i => ¬ P i)).l, False) :
    ∀ᶠ i in R.l, P i :=
  (under_iff.mp he).mono fun _ h => by_contra h

lemma Pullback.protect (H : Pullback β U ν₀ 𝓜 S) (R : Regime ι) (L : ℝ) :
    ∀ᶠ i in R.l, Protected β U ν₀ 𝓜 S (R.h i) (R.h i ^ L) := by
  let p (i : ι) := ¬ Protected β U ν₀ 𝓜 S (R.h i) (R.h i ^ L)
  let T := under R p
  apply avoid_bad
  have he : ∀ᶠ i in T.l, ∃ l f, WMode B.d U β.field (density N) (T.h i) l f ∧
      |l| ≤ 2*S ∧ ¬ ∃ a u, MMode ν₀ 𝓜 (T.h i) a u ∧ |a-l| < T.h i ^ L := by
    filter_upwards [under_mem R p] with i hi
    by_contra hh
    apply hi
    exact fun l f hm hl => by_contra fun hn => hh ⟨l,f,hm,hl,hn⟩
  obtain ⟨l,f,hf⟩ := select₂ he
  have hm : ∀ᶠ i in T.l, Modes β U (T.h i) (Icc (-(2*S)) (2*S))
      (fun _ : Fin 1 => l i) (fun _ => f i) :=
    hf.mono fun _ h => ⟨fun _ => ⟨abs_le.mp h.2.1,h.1⟩,fun j q hq => (hq (Subsingleton.elim j q)).elim⟩
  obtain ⟨w,y,ht⟩ := H.transport hm
  exact (hf.and (ht.close (FieldEnergy.systems H.calibrated H.models T) L 0)).mono
    fun _ h => h.1.2.2 h.2

lemma inside (hw : Window ν₀ 𝓜 S L k h a t) (hz : s ∈ Icc a t) : |s| ≤ S :=
  abs_le.mpr ⟨hw.1.le.trans hz.1,hz.2.trans hw.2.1.le⟩

lemma separate (hw : Window ν₀ 𝓜 S L k h a t)
    {u : Packet r₀} (hu : MMode ν₀ 𝓜 h μ u)
    (hm : μ ∉ Icc a t) (hz : s ∈ Icc a t) : h^L ≤ |μ-s| := by
  obtain ⟨ha,ht⟩ := hw.2.2.2.2 _ _ hu
  rcases not_and_or.mp hm with ha' | ht'
  · have h' : μ < a := lt_of_not_ge ha'
    rw [abs_of_neg (sub_neg.mpr h')] at ha
    linarith [hz.1,neg_le_abs (μ-s)]
  · have h' : t < μ := lt_of_not_ge ht'
    rw [abs_of_pos (sub_pos.mpr h')] at ht
    linarith [hz.2,le_abs_self (μ-s)]

end Corner.ReverseTransfer
