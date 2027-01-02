module
public import Resonant.ShapeODE.Divide

@[expose] public noncomputable section
namespace Corner.ShapeODE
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

abbrev Plane := ℝ × ℝ
abbrev Profile := Plane → Line
abbrev Sector (K : Set ℝ) := K ×ˢ (univ : Set ℝ)
lemma opened (ho : IsOpen K) : IsOpen (Sector K) := ho.prod isOpen_univ

structure Growing (K : Set ℝ) (m : ℤ) (F : Profile) : Prop where
  both : Both (Sector K) m F
  periodic : ∀ ρ ∈ K, ∀ x, F (ρ,x+period) = F (ρ,x)

def scale (P : Revolution) (p : Plane) := (radius P p.1 p.2)⁻¹
def lead (v : Normal) (P : Revolution) := potential v.lower (scale P)

lemma positive_scale (hf : TorusFamily P) : Positive (Sector P.I) (scale P) :=
  ⟨fun p hp => ((radius_smooth hf _ hp.1).2 p.2).inv (positive_radius hf hp.1 p.2).ne',
    fun p hp => inv_pos.mpr (positive_radius hf hp.1 p.2)⟩

lemma period_scale (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    scale P (ρ,x+period) = scale P (ρ,x) :=
  congrArg Inv.inv ((radius_smooth hf _ hr).1 x)

lemma positive_cube (hf : TorusFamily P) :
    Positive (Sector P.I) (fun p => scale P p ^ 3) :=
  ⟨fun _ hp => ((positive_scale hf).1 _ hp).pow _,fun _ hp => pow_pos ((positive_scale hf).2 _ hp) _⟩

lemma leading (hv : Calibrated v) (hf : TorusFamily P) : Growing P.I 1 (lead v P) := by
  have hu := (positive_scale hf).ends (opened hf.1) hv.lower.smooth
    (Decay.correction_tail hv.lower.transfer hv.lower.even) (fun _ _ => rfl)
  refine ⟨hu.symbol (positive_cube hf) (opened hf.1),fun ρ hr x => ?_⟩
  change scaled v.lower (scale P (ρ,x+period)) = scaled v.lower (scale P (ρ,x))
  rw [period_scale hf hr]

lemma leading_value (v : Normal) (P : Revolution) (ρ s x : ℝ) :
    lead v P (ρ,x) s = v.lower (s / radius P ρ x) / (radius P ρ x)^2 := by
  change (radius P ρ x)⁻¹ ^ 2 * v.lower ((radius P ρ x)⁻¹ * s) = _
  rw [inv_pow,inv_mul_eq_div,inv_mul_eq_div]

lemma periodic_solve (hv : Calibrated v) (hf : TorusFamily P) (hh : Growing P.I j F) :
    ∃ Y, Growing P.I ((j:ℤ)-1) Y ∧
      ∀ p ∈ Sector P.I, act (lead v P) Y p = F p := by
  obtain ⟨Y,hy,he⟩ := solve hv.lower hv.no_zero (opened hf.1) (positive_scale hf)
    (positive_cube hf) (fun _ _ => rfl) j hh.both
  have hx (ρ : ℝ) (hr : ρ ∈ P.I) (x : ℝ) :
      Exact (scaled v.lower (scale P (ρ,x))) (F (ρ,x)) (Y (ρ,x)) := by
    have hp : (ρ,x) ∈ Sector P.I := ⟨hr,trivial⟩
    exact ⟨(hy.reg.slice hp).of_le (by simp),hy.bound.growth hp,
      fun s => congrFun (he _ hp) s⟩
  refine ⟨Y,⟨hy,fun ρ hr x => ?_⟩,he⟩
  have hs := hx ρ hr (x+period)
  rw [period_scale hf hr,hh.periodic ρ hr] at hs
  exact hs.unique ((positive_scale hf).2 (ρ,x) ⟨hr,trivial⟩) hv.lower hv.no_zero (hx ρ hr x)

end Corner.ShapeODE
