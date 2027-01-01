module
public import Resonant.Shell.Transfer
public import Resonant.Control.Result
public import Resonant.Means.Result
public import Resonant.Reference.Result

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Folds Reduce Away Crossing Isolate RankOne Locality
variable {B B' : Base N} {D : Set (E N)} {J : ℕ → ℕ} {P Q : ℝ}

lemma alpha_unique {D : Set (E N)} (ha : AlphaRange v d D a)
    (hc : ∀ x ∈ D, alpha v d x = v.a) : a = v.a := by
  obtain ⟨⟨x,hx,h⟩,y,hy,h'⟩ := ha
  rw [hc _ hx] at h
  rw [hc _ hy] at h'
  exact le_antisymm h' h

lemma offsets {D : Set (E N)} {W : Set (Field N)} {σ n : ℕ → ℕ}
    (hc : ControlData v d D U H L r W a σ n)
    (ha : ∀ x ∈ D, alpha v d x = v.a)
    (ho : ∀ j, Count d (H j) (U (H j)) (Iio (-(H j^L))) (J j)) :
    ControlData v d D U H L r W v.a σ (J ∘ σ) := by
  have he : n = J ∘ σ := by
    obtain ⟨_,_,w,_,_,hw,_,_,ht,_⟩ := hc
    rw [hw] at ht
    exact funext fun i => (ht i).unique (ho (σ i))
  rw [← he,← alpha_unique hc.2.1 ha]
  exact hc

theorem exterior (hv : Calibrated v) (hd : Geometry d) (hN : 2 ≤ N)
    (hj : SphereJets v d k I χ) (hs : Splitting v N k I χ) :
    SphericalExtension v d k I χ := by
  obtain ⟨U,R,hu,hr,hr',H,h⟩ := hs
  have hw : ZonalWitness v N k I χ U R H := ⟨hu,hr,hr',h⟩
  obtain ⟨V,hV⟩ := RefBuild.single_reference hv hd hj.2.1
  obtain ⟨m,_,_,hg,hi,hc,ht,ha⟩ := zonal_transfer hv hN U R H hw d hd hj V hV
  have hn := (unit_connected hN).nonempty
  refine ⟨H ∘ (fun j => m+2*j),fun j => m+2*j,hg,fun j => by dsimp; omega,ht,
    ⟨U,(linked hN hw hd hj hV).ref,fun j => (hc j).1⟩,
    V,hV,hi,genericMeans v hv d hd _ hj.2.1 hn V hV _ _ _ hi,?_⟩
  intro W hW r hr
  obtain ⟨a,σ,n,hc'⟩ := prescribeFromMode v hv d hd _ hj.2.1 hn V hV _ _ _ hi W hW r hr
  exact ⟨σ,offsets (J := fun j => offset N (m+2*j)) hc' ha (fun j => (hc j).2)⟩

end Corner.Shell
