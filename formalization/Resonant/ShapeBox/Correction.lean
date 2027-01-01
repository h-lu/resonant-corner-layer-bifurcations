module
public import Resonant.ShapeBox.Gate

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

open FlatForm (wt)

def patch (B : Block v P) (S : Scale) (d : ι → ℝ) (R : Regime ι) (i j : Axis)
    (l : ι) (u : ShapeCut.Box) :=
  Strip.correction S (B.Y (shape d l u)) (time R l u) i j u.2.2

lemma corrected (hs : S.L.potential = v.lower) (hd : B.Regular q.1 q.2)
    (he : ValidAt P q (z,x)) (i j : Axis) :
    Strip.correction S (B.Y q.1) q.2 i j (z,x) =
      switch (B.Y q.1) q.2 z * ShapeKinetic.change B i j q (z,x) * wt q.2 i * wt q.2 j := by
  by_cases hp : InBand q.2 (z,x)
  · rw [← change_eq B hp he]
    exact Band.restore hs (B.Y q.1) ⟨q.2,(z,x),hp⟩ i j
  have h₀ : switch (B.Y q.1) q.2 z = 0 := hd.off (le_of_not_ge hp)
  rw [Strip.correction,mask,h₀,zero_mul,zero_mul,zero_mul,zero_mul]

lemma place_cont (d : ι → ℝ) (R : Regime ι) (l : ι) : ContDiff ℝ ∞ (place d R l) := by
  unfold place shape time
  fun_prop

namespace Sample
variable (H : Sample B R d p)
include H

lemma weights (i : Axis) (n : ℕ) :
    Path R (Spot p) false n (fun l u => wt (time R l u) i) := by
  fin_cases i
  · exact Run.const _ _ _ 1
  · exact Run.const _ _ _ 1
  exact H.time_path _

lemma good :
    ∀ᶠ l in R.l, ∀ᶠ u in 𝓝 (Spot p l),
      ValidAt P (place d R l u) u.2.2 ∧ B.Regular (shape d l u) (time R l u) := by
  filter_upwards [R.down.eventually B.open_at,H.inner,H.shrink.eventually (tube B)]
    with l ho hl ht
  have hh := Mixed.nearby ((ht _ (interior_subset hl) (p l).2).log B.family)
  let G (u : ShapeCut.Box) := ((shape d l u,angle u),time R l u * axial u)
  have hg : Continuous G := by unfold G shape time angle axial; fun_prop
  have he : G (Spot p l) = ((d l,(p l).2),R.h l*(p l).1) := by simp [G,shape,time,axial,angle]
  have hf := hg.continuousAt (x := Spot p l)
  have hp := (place_cont d R l).continuous.continuousAt (x := Spot p l)
  rw [ContinuousAt,he] at hf
  rw [ContinuousAt,place_spot] at hp
  exact (hf.eventually hh).and (hp.eventually (ho _ hl))

theorem correction (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    Path R (Spot p) false n (patch B S d R i j) := by
  apply ((((H.gate n).mul (H.change i j n)).mul (H.weights i n)).mul (H.weights j n)).congr
  filter_upwards [H.good] with l hl
  exact hl.mono fun _ hu => corrected hs hu.2 hu.1 i j

end Sample

end Corner.ShapeBox
