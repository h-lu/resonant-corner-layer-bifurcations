module
public import Resonant.FibreShape.Profiles
public import Resonant.ShapeSum.Potential
public import Resonant.ShapeSum.Inner
public import Resonant.ShapeSum.Model
public import Resonant.ShapeTail.Wide

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeSum.Potential
namespace Corner.ShapeSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut
variable {h₀ : Chosen P K S θ α}

lemma axial_smooth_term (h₀ : Chosen P K S θ α) (hs : AxialProfiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (j : ℕ) (z x h : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ShapeCut.Box => sumTerm P S θ α j p.1 p.2.1 p.2.2.1 p.2.2.2)
      (ρ,h,z,x) :=
  (((h₀.cut.2.1.contDiffAt.comp _ (contDiffAt_snd.fst.div_const (α j))).mul
    (contDiffAt_snd.fst.pow (j+1))).mul (smooth_profile hf (hs.data (j+1)) hr z x h))

lemma axial_joint_raw (h₀ : Chosen P K S θ α) (hs : AxialProfiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (hh : 0 < h) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ShapeCut.Box => raw P S θ α p.1 p.2.1 p.2.2.1 p.2.2.2)
      (ρ,h,z,x) := by
  obtain ⟨n,hn⟩ := (local_finite h₀ hh ρ z x).exists
  have he : ContDiffAt ℝ ∞ (full P S θ α) (ρ,h,z,x) := by
    apply ContDiffAt.congr_of_eventuallyEq _ hn
    exact ContDiffAt.sum fun j _ => axial_smooth_term h₀ hs hf hr j z x h
  exact contDiffAt_const.mul ((smooth_profile hf (hs.data 0) hr z x h).add he)
end Corner.ShapeSum

-- Fibre-weighted version of Resonant.ShapeSum.Inner
namespace Corner.ShapeSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut
variable {h₀ : Chosen P K S θ α}

lemma axial_periodic (hs : AxialProfiles v P S) (hf : TorusFamily P) (hr : ρ ∈ P.I)
    (θ : Line) (α : ℕ → ℝ) (h z : ℝ) : Function.Periodic (raw P S θ α ρ h z) period := by
  intro x
  unfold raw full
  rw [(growth hf (hs.data 0)).periodic ρ hr x]
  congr 2
  apply tsum_congr
  intro j
  change θ (h / α j) * h^(j+1) * ShapeCut.rad P (S (j+1)) (ρ,x+period) z =
    θ (h / α j) * h^(j+1) * ShapeCut.rad P (S (j+1)) (ρ,x) z
  rw [(growth hf (hs.data (j+1))).periodic ρ hr x]
end Corner.ShapeSum

-- Fibre-weighted version of Resonant.ShapeSum.Model
namespace Corner.ShapeSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut
variable {h₀ : Chosen P K S θ α}

lemma axial_first (hs : AxialProfiles v P S) (hf : TorusFamily P) (hr : ρ ∈ P.I)
    (θ : Line) (α : ℕ → ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (model P S θ α ρ).first) ∧
    (∀ z, Function.Periodic ((model P S θ α ρ).first z) period) ∧
    ∃ C > 0, ∀ z x, |(model P S θ α ρ).first z x| ≤ C*(1+z^2) := by
  have hg : Growing P.I (2:ℕ) (ShapeCut.rad P (S 1)) := growth hf (hs.data 1)
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,fun z => (hg.smooth_at z ρ hr).1,?_⟩
  · exact (hg.reorder hr p.2 p.1).comp (f := fun p : Plane => (ρ,p)) p
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨C,hC,hb⟩ := hg.value (singleton_subset_iff.mpr hr) isCompact_singleton
  refine ⟨C*2,by positivity,fun z x => (hb ρ (mem_singleton ρ) z x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs z,sq_nonneg (1-|z|)]) hC.le

lemma axial_smooth (h₀ : Chosen P K S θ α) (hs : AxialProfiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) : ModelSmooth (model P S θ α ρ) := by
  have hg := frame hf hr
  obtain ⟨h₁,h₂,h₃⟩ := axial_first hs hf hr θ α
  refine ⟨hg.rho,Curve.period_pos,?_,hg.sm,hg.per,fun x => ⟨hg.pos x,hg.speed x⟩,
    h₁,h₂,h₃,Curve.gate_spec.1,Curve.gate_spec.2.1,Curve.gate_spec.2.2,?_⟩
  · intro g h
    rcases h with rfl|h
    · exact ⟨hg.ga,hg.gp⟩
    rw [mem_singleton_iff] at h
    subst g
    exact ⟨hg.ns,hg.np⟩
  filter_upwards [self_mem_nhdsWithin] with h hh z _
  refine ⟨axial_periodic hs hf hr θ α h z,fun x => ?_⟩
  exact (axial_joint_raw h₀ hs hf hr hh z x).comp
    (f := fun p : ℝ × ℝ × ℝ => (ρ,p)) (h,z,x) (contDiffAt_const.prodMk contDiffAt_id)
end Corner.ShapeSum

-- Fibre-weighted version of Resonant.ShapeTail.Wide
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

theorem axial_select (hs : AxialProfiles v P S) (hf : TorusFamily P) (hk : K ⊆ P.I)
    (hc : IsCompact K) : ∃ θ α, Selection P K S θ α := by
  obtain ⟨θ,ht⟩ := RefBuild.cut_exists one_pos
  have hh (j : ℕ) : Growing P.I (j+2:ℕ) (ShapeCut.rad P (S (j+1))) :=
    (ShapeCut.growth hf (hs.data (j+1))).mono (by omega)
  obtain ⟨α,hd,ha,hb⟩ := choose_width
    (D := fun j => Wide K θ j (ShapeCut.rad P (S (j+1)))) (fun j => shrink (hh j) hf.1 hk hc ht)
  refine ⟨θ,α,⟨ht,hd,ha,?_⟩,hb⟩
  intro j ρ hr h h' z hz
  exact hb j ρ hr h h' z (hz.trans (by linarith [show 0 ≤ Rlog h from sq_nonneg _]))
end Corner.ShapeTail
