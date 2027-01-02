module
public import Resonant.Packets.Reflection

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {P : System v M h} {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}

def RealCoeff (M : Fin r → Cylinder) (ξ : Coeff S r) :=
  ∀ i m, ξ i (-m) = reflect S (ξ i m) ∧ ((M i).toroidal = false → m ≠ 0 → ξ i m = 0)

lemma real_code (S : Scale) (hY : realDomain M Y) : RealCoeff M (code S Y) :=
  fun _ _ => ⟨code_mirror _ hY _ _,code_plane _ hY⟩

lemma reflect_scale (u : graph S.A) (a : ℝ) :
    reflect S ((a:ℂ) • u) = (a:ℂ) • reflect S u := by
  apply J_injective S.L S.A
  rw [map_smul]
  apply (reflect_rep (S := S) (realizes ((a:ℂ) • u))).val.eq
  apply ((reflect_rep (S := S) (realizes u)).val.smul (a:ℂ)).congr
  have ha := (realizes u).val.smul (a:ℂ)
  rw [← map_smul] at ha
  have he := ha.unique (realizes ((a:ℂ) • u)).val
  change WaveEqual ((a:ℂ) • star (jet u).val) _
  have hh : star ((a:ℂ) • (jet u).val) = (a:ℂ) • star (jet u).val := by
    rw [star_smul,Complex.star_def,Complex.conj_ofReal]
  rw [← hh]
  exact EventuallyEq.star he

lemma RealCoeff.sub (hξ : RealCoeff M ξ) (hη : RealCoeff M η) : RealCoeff M (ξ-η) := by
  intro i m
  simp only [Pi.sub_apply,(hξ i m).1,(hη i m).1,reflect_sub]
  exact ⟨trivial,fun hp hm => by rw [(hξ i m).2 hp hm,(hη i m).2 hp hm,sub_zero]⟩

def Rapid (u : graph S.A) := ∃ f, rapidWave f ∧ Rep (J S.A u) f

lemma rapid_lift (S : Scale) (hf : rapidWave f) : Rapid (S := S) (Meridian.lift S hf) :=
  ⟨f,hf,(lifted S hf).val⟩

lemma rapid_zero (S : Scale) : Rapid (S := S) 0 := ⟨0,zero_rapid,(Represents.zero _).val⟩

lemma Rapid.add (hu : Rapid u₂) (hv : Rapid v₂) : Rapid (u₂+v₂) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hd⟩ := hv
  exact ⟨_,add_rapid hf hg,by rw [map_add]; exact he.add hd⟩

lemma Rapid.smul (hu : Rapid u₂) (s : ℂ) : Rapid (s • u₂) := by
  obtain ⟨f,hf,he⟩ := hu
  exact ⟨_,smul_rapid hf s,by rw [map_smul]; exact he.smul s⟩

lemma Rapid.reflect (hu : Rapid u₂) : Rapid (Packets.reflect S u₂) := by
  obtain ⟨f,hf,he⟩ := hu
  rw [lift_ext hf he,reflect_rapid]
  exact rapid_lift _ _

lemma conj_field (S : Scale) (hu : RealPacket M u) : RealCoeff M (fields S u) :=
  real_code S (embedded hu)

lemma finite_cut {E : Type} [Zero E] {u : ℤ → E} (n : ℕ)
    (ht : ∀ m, n < m.natAbs → u m = 0) : (Function.support u).Finite := by
  refine (Set.finite_Icc (-(n:ℤ)) n).subset ?_
  intro m hm
  have hh : m.natAbs ≤ n := le_of_not_gt fun h => hm (ht m h)
  change -(n:ℤ) ≤ m ∧ m ≤ (n:ℤ)
  omega

lemma synthesize (hξ : RealCoeff M ξ) (hr : ∀ i m, Rapid (ξ i m))
    (hf : ∀ i, (Function.support (ξ i)).Finite) :
    ∃ u, RealPacket M u ∧ fields S u = ξ := by
  choose u hu he using hr
  have hz (i : Fin r) (m : ℤ) (h : ξ i m = 0) : u i m = 0 := by
    have ha := he i m
    rw [h,map_zero] at ha
    exact rapid_ext (hu i m) zero_rapid (ha.unique Rep.zero)
  refine ⟨u,fun i => ⟨(hf i).subset (fun m hm h => hm (hz i m h)),
    fun m => ⟨hu i m,?_,fun hp hm => hz i m ((hξ i m).2 hp hm)⟩⟩,?_⟩
  · have ha := he i (-m)
    rw [(hξ i m).1,lift_ext (hu i m) (he i m),reflect_rapid,J_lift] at ha
    exact rapid_ext (hu i _) (star_rapid (hu i m)) (ha.unique (read (mem (star_rapid (hu i m)))))
  · funext i m
    exact (encoded_rapid S (hu i m)).trans (lift_ext _ (he i m)).symm


end Corner.Packets
