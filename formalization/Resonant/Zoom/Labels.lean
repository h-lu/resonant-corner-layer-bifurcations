module
public import Resonant.Zoom.Classify

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma no_cross (hd : Geometry d) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, Member d B M θ h u → ∀ y ∈ d.surface, u y ≠ d.p y := by
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose A hm a hy ha using ha
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨y,hy',hb⟩ := cluster (U := U) (a := a) hd.2.2.2.2.2.1 (Eventually.of_forall hy)
  have V : View U d a h y :=
    ⟨Eventually.of_forall hy,hb,hy',ht.mono_left (Ultrafilter.of_le _)⟩
  have hm' := Eventually.of_forall (f := (U : Filter ℕ)) hm
  apply V.central hd ho hm'
  apply tendsto_nhds_unique ((V.state_jets hd hm').bdd.lim 0)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by simp [state,sample,zoom,ha])

lemma sign_unique {D E : Set (Corner.E N)} (hD : Label d D) (hE : Label d E)
    (hp : ProfileSign d D f) (hq : ProfileSign d E f) : D = E := by
  ext x
  constructor
  · intro hx
    by_contra hn
    exact (hp.1 x hx).not_ge (hq.2 x ⟨hD.1 hx,hn⟩).le
  · intro hx
    by_contra hn
    exact (hq.1 x hx).not_ge (hp.2 x ⟨hE.1 hx,hn⟩).le

lemma single_label (hd : Geometry d) (hf : ClassicalField d f)
    (hn : ∀ x ∈ d.surface, f x ≠ d.p x) : ∃! D, Label d D ∧ ProfileSign d D f := by
  let D := {x ∈ d.surface | f x < d.p x}
  have hp : ProfileSign d D f := by
    refine ⟨fun _ h => h.2,fun x hx => ?_⟩
    exact (hn x hx.1).symm.lt_of_le (not_lt.mp fun h => hx.2 ⟨hx.1,h⟩)
  have hl : Label d D := by
    refine ⟨fun _ h => h.1,fun x hx y hy => ⟨connectedComponentIn_subset _ _ hy,?_⟩⟩
    rw [← sub_neg]
    have hc : ContinuousOn (f-d.p) d.surface :=
      fun z hz => ((hf.1 _ hz.1).continuousAt.sub (hd.mean_smooth _ hz.1).continuousAt).continuousWithinAt
    exact isPreconnected_connectedComponentIn.gt_of_ne
      (hc.mono (connectedComponentIn_subset _ _))
      (fun z hz => sub_ne_zero.mpr (hn z (connectedComponentIn_subset _ _ hz)))
      ⟨x,mem_connectedComponentIn hx.1,sub_neg.mpr hx.2⟩ hy
  exact ⟨D,⟨hl,hp⟩,fun _ h => sign_unique h.1 hl h.2 hp⟩

lemma recover_label (hd : Geometry d) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, Member d B M θ h u → ∃! D, Label d D ∧ ProfileSign d D u :=
  (no_cross hd B ho).mono fun _ hi _ hm => single_label hd hm.1.2.1 (hi _ hm)

end Corner.Zoom

