module
public import Resonant.ShapeDefect.Profiles
public import Resonant.Weave.Choose

@[expose] public noncomputable section
namespace Corner.ShapeCut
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

abbrev Box := ℝ × ℝ × ℝ × ℝ

def rad (P : Revolution) (F : Profile) := stretch F (Function.uncurry (radius P))

lemma growth (hf : TorusFamily P) (hg : Growing P.I m₀ F) :
    Growing P.I m₀ (rad P F) := by
  have hp : Positive (Sector P.I) (Function.uncurry (radius P)) :=
    ⟨fun p hh => (radius_smooth hf _ hh.1).2 p.2,fun p hh => positive_radius hf hh.1 p.2⟩
  refine ⟨hg.both.dilate (opened hf.1) hp,fun r hr x => ?_⟩
  ext s
  simp only [rad,stretch,Function.uncurry,hg.periodic r hr,(radius_smooth hf r hr).1 x]

structure Site (K : Set ℝ) where
  ρ : ℝ
  inside : ρ ∈ K
  z : ℝ
  x : ℝ
  t : ℝ
  lit : t ∈ Icc (0:ℝ) 1

def entry (i : Site K) (q : Box) : ShapeODE.Point := (i.ρ*Real.exp q.1,q.2.2)
def origin (i : Site K) : ShapeODE.Point := (0,i.z,i.x)
def weight (j : ℕ) (i : Site K) := (1+|i.z|)^j
def centered (F : Profile) (i : Site K) (q : ShapeODE.Point) :=
  ShapeODE.joint F (q+origin i)

lemma weighted (hg : Growing I j F) (ho : IsOpen I) (hk : K ⊆ I) (hc : IsCompact K) :
    Weighted (weight j) (fun i : Site K => entry i 0) (centered F) := by
  have he (i : Site K) : entry i 0 + origin i = (i.ρ,i.z,i.x) := by
    ext <;> simp [entry,origin]
  refine ⟨fun i => by unfold weight; positivity,fun i => ?_,fun k => ?_⟩
  · have hs : ContDiffAt ℝ ∞ (ShapeODE.joint F) (entry i 0 + origin i) :=
      (he i).symm ▸ (show ContDiffAt ℝ ∞ (ShapeODE.joint F) (i.ρ,i.z,i.x) from
        hg.reorder (hk i.inside) i.x i.z)
    exact hs.comp (f := fun q => q+origin i) _ (contDiffAt_id.add contDiffAt_const)
  obtain ⟨C,hC,hb⟩ := hg.estimate ho hk hc k
  refine ⟨C,hC,fun i => ?_⟩
  unfold centered
  rw [iteratedFDeriv_comp_add_right,he]
  exact hb _ i.inside _ _

lemma argument (hc : IsCompact K) :
    Tame (fun _ : Site K => (0:Box)) entry := by
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  have ha : Tame (fun _ : Site K => (0:Box)) (fun i _ => i.ρ) :=
    Lens.bounded_const ⟨max C 1,by positivity,fun i => (hC _ i.inside).trans (le_max_left ..)⟩
  exact (ha.mul (Lens.at_zero contDiff_fst.exp)).pair (Lens.at_zero contDiff_snd.snd)

end Corner.ShapeCut
