module
public import Resonant.PulseSheet.Index

@[expose] public noncomputable section
namespace Corner.PulseSheet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}

lemma transfer {g : Field N} {v : X A} {w : X B}
    (h : A.d.closed = B.d.closed) (hv : Realizes A g v) (hw : Realizes B g w)
    (ha : ‖w‖ ≤ a) : ‖v‖ ≤ a := by
  apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans ha)).mpr
  intro x
  have hx : x.val ∈ B.d.closed := h ▸ x.property
  rw [← hv x,hw ⟨x.val,hx⟩]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans ha

lemma signed (s : Ready B A.d U χ H L T δ β c t)
    (hm : Margin A U (timeH H t) j (H^L)) (hy : |y| ≤ H^β) :
    SignedInertia A.d (timeH H t) (sheet U χ H (PulseRoot.back B A.d U χ H δ) t y) j y := by
  have hl := s.inside.line y hy
  have hx := hl.preimage.le
  have ho := s.complete.eigen _ hy
  have hs : Slice A A.d U χ H L T t :=
    ⟨rfl,s.slice.hp,s.slice.hq,s.slice.pos,s.slice.neu,s.slice.reg,s.slice.frame,
      s.slice.center,s.slice.gap,s.slice.smooth,s.slice.minimum⟩
  have hv := hs.wave_real hx
  have hu : Realizes A (U (timeH H t)) hm.reg.spectrum.base := hm.reg.spectrum.base_eq
  have ha := perturb (alone_of_margin hm) (classical hs hx) (hu.add (hv.smul _))
    (transfer s.slice.closed hv (s.slice.wave_real hx) (s.small _ hx).2) ho.1.1 ho.2.1
  exact signed_congr ha.2 (fun he => (hl.relative s.inside.vertical).trans
    (by rw [he,zero_mul])) (hl.sign s.inside.vertical)

theorem ordered (s : ∀ t ∈ timeBox H p, Ready B A.d U χ H L T δ β c t) (hh : 0 < H) :
    ∃ j, Count A.d H (U H) (Iio (-(H^L/2))) j ∧
      ∀ t ∈ timeBox H p, ∀ y, y^2 = -χ.m t →
        SignedInertia A.d (timeH H t)
          (sheet U χ H (PulseRoot.back B A.d U χ H δ) t y) j y := by
  have hs := ready s
  obtain ⟨j,hj,hm⟩ := index (A := A) (U := U) (χ := χ) (H := H) (p := p)
    (L := L) (T := T) (fun t ht => hs.slice _ (abs_le.mpr ht)) hh
  exact ⟨j,hj,fun t ht y hy => signed (s _ ht) (hm t ht) (PulseRoot.inside (s _ ht) hy).le⟩


end Corner.PulseSheet
