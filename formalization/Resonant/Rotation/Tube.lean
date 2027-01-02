module
public import Resonant.Rotation.Distance

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

lemma tube_inverse (hd : Geometry d) (hp : HalfSpace d) (T : Outside.Collar d)
    (hy : quotient (k+1) j y ∈ d.surface) (ht : |t| < T.R) (r : ℝ) :
    let z := (rotated d j r).atR y t
    T.ρ (quotient (k+1) j z) = t ∧
      ray (dir (k := k) (j := j) z) (T.π (quotient (k+1) j z)) = y := by
  have hm := hp _ hy.1
  have he : (rotated d j r).atR y t =
      ray (dir (k := k) (j := j) y) (d.atR (quotient (k+1) j y) t) := by
    have ha := atR hd hp (dir_norm hm) hy.1 r t
    rwa [recover hm] at ha
  have hu : infDist (d.atR (quotient (k+1) j y) t) d.surface < T.R := by
    exact (infDist_le_dist_of_mem hy).trans_lt ((Outside.tube_distance hd hy t).trans_lt ht)
  have hs := hp _ (subset_closure (T.local_info _ hu).1)
  obtain ⟨h₁,h₂⟩ := T.inverse _ hy _ ht
  dsimp only
  rw [he,section_eq (dir_norm hm) hs.le,fixed (dir_norm hm) hs,h₁,h₂,recover hm]
  exact ⟨rfl,rfl⟩

theorem tubular (hd : Geometry d) (hp : HalfSpace d) (j : ℕ) :
    Tubular (rotated d j d.r₀) := by
  obtain ⟨T⟩ := Outside.collar hd
  refine ⟨hd.tube.1,T.R,T.radius,T.ρ ∘ quotient (k+1) j,
    fun x => ray (dir (k := k) (j := j) x) (T.π (quotient (k+1) j x)),?_,?_⟩
  · intro x hx
    obtain ⟨hi,hs,ht,ha,he,hv,hu,hg⟩ := T.local_info _ ((lower hd hp x _).trans_lt hx)
    have hn := hp _ (subset_closure hi)
    have hm := smooth hn
    have hd' : dist (quotient (k+1) j x) (T.π (quotient (k+1) j x)) =
        infDist (quotient (k+1) j x) d.surface := by
      conv_lhs => lhs; rw [he]
      exact (Outside.tube_distance hd ha _).trans hv
    have hπ := (joint k j).contDiffAt.comp x ((direction_smooth hn).prodMk (ht.comp x hm))
    refine ⟨hi,hs.comp x hm,hπ,?_,?_,hv.trans (nearest hd hp hn ha hd' d.r₀).symm,?_,hg⟩
    · rw [surface hp,mem_preimage,section_eq (dir_norm hn) (hp _ ha.1).le]
      exact ha
    · simp only [Function.comp_apply]
      rw [atR hd hp (dir_norm hn) ha.1,← he,recover hn]
    rw [surface hp]
    intro y hy hy'
    exact equal hp hn hy (hy'.trans hv) (fun b hb hb' => hu b hb (hb'.trans hv.symm))
  rw [surface hp]
  intro y hy t ht
  exact tube_inverse hd hp T hy ht d.r₀

theorem geometry (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (ht : Tubular (rotated d j r)) : Geometry (rotated d j r) := by
  have hk := hd.dim
  refine ⟨by omega,domain hd hp hj r,smooth_field hp hd.mean_smooth _ _,
    smooth_field hp hd.gap_smooth _ _,nonempty hd hp j r,?_,?_,?_,ht⟩
  · rw [surface hp]
    exact compact (D := d.surface) hp (fun _ hy => hy.1) hd.surface_compact j
  · rw [surface hp]
    exact preimage_mono hd.surface_subset
  rw [surface hp]
  intro x hx
  have hx' : quotient (k+1) j x ∈ d.surface := hx
  rw [kappa hd hp hx'.1]
  exact hd.positive _ hx'

end Corner.Rotation
